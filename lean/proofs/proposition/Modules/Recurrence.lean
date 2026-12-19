import Target

namespace KohenRecurrence

def Recurs {α : Type*} (b : ℕ→α) : Prop :=
    ∀ i length : ℕ, ∃ j : ℕ, 0<j ∧ ∀ k : ℕ, k<length → b (i+k)=b (i+j+k)

def Returns {α : Type*} (b : ℕ→α) (L j : ℕ) : Prop :=
    ∀ k<L, b k=b (j+k)

lemma return_extend {α : Type*} (b : ℕ→α) (h : Recurs b) (L m : ℕ) :
    ∃ f : ℕ→ℕ, (∀ i < m, f i < f (i+1)) ∧
      (∀ i j, i ≤ j → j ≤ m → Returns b L (f j-f i)) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0, by omega,?_⟩
    intro i j hij hj k hk
    simp
  | succ m ih =>
    obtain ⟨f,hmono,hf⟩ := ih
    have hle (i : ℕ) (hi : i ≤ m) : f i≤f m := by
      have hm : StrictMonoOn f (Set.Iic m) := by
        apply strictMonoOn_of_lt_succ Set.ordConnected_Iic
        intro a _ _ ha
        exact hmono a (by change a+1≤_ at ha; omega)
      exact hm.monotoneOn (Set.mem_Iic.mpr hi) (Set.mem_Iic.mpr le_rfl) hi
    obtain ⟨t,ht,hrec⟩ := h 0 (f m+L)
    let g := fun i => if i ≤ m then f i else f m+t
    refine ⟨g,?_,?_⟩
    · intro i hi
      have hib : i ≤ m := by omega
      rw [show g i=f i by simp [g,hib]]
      by_cases hh : i+1 ≤ m
      · rw [show g (i+1)=f (i+1) by simp [g,hh]]
        exact hmono i (by omega)
      · have hi' : i=m := by omega
        rw [show g (i+1)=f m+t by simp [g,hh],hi']
        omega
    · intro i j hij hj k hk
      by_cases hj' : j ≤ m
      · simpa [g,hj',show i ≤ m by omega] using hf i j hij hj' k hk
      · have hje : j=m+1 := by omega
        subst j
        by_cases hi' : i ≤ m
        · have he : g (m+1)-g i=(f m-f i)+t := by
            simp [g,hi']
            have hh := hle i hi'
            omega
          rw [he]
          have hbound : f m-f i+k<f m+L := by omega
          have hh := hrec (f m-f i+k) hbound
          simp only [zero_add] at hh
          rw [hf i m hi' (by omega) k hk, Nat.add_right_comm, hh]
          congr 1; omega
        · have h : i=m+1 := by omega
          rw [h,Nat.sub_self,zero_add]

lemma return_multiple {α : Type*} (b : ℕ→α) (h : Recurs b) (L d : ℕ) (hd : d>0) :
    ∃ j : ℕ, 0<j ∧ d∣j ∧ Returns b L j := by
  obtain ⟨f,hm,hf⟩ := return_extend b h L d
  have hmono : StrictMonoOn f (Set.Iic d) := by
    apply strictMonoOn_of_lt_succ Set.ordConnected_Iic
    intro a _ _ ha
    exact hm a (by change a+1≤_ at ha; omega)
  let g : Fin (d+1) → Fin d := fun i => ⟨f i%d,Nat.mod_lt _ hd⟩
  have hnot : ¬Function.Injective g := by
    intro hinj
    have hcard := Fintype.card_le_of_injective g hinj
    simp at hcard
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hnot
  wlog hij : i<j generalizing i j
  · exact this j i he.symm (Ne.symm hne) (by omega)
  have hval : f i<f j := hmono (by simp; omega : (i:ℕ) ∈ Set.Iic d) (by simp; omega : (j:ℕ) ∈ Set.Iic d) hij
  have hmod : f i%d=f j%d := congrArg Fin.val he
  have hmji : f i≤f j := le_of_lt hval
  have hmodEq : f j ≡ f i [MOD d] := hmod.symm
  have hsub := Nat.ModEq.sub hmji (le_refl (f i)) hmodEq (Nat.ModEq.refl (f i))
  refine ⟨f j-f i,by omega,?_, hf i j (by omega) (by omega)⟩
  exact Nat.modEq_zero_iff_dvd.mp (by simpa using hsub)

end KohenRecurrence
