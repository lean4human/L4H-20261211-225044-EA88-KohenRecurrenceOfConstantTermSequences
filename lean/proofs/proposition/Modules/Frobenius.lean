import Recurrence

open AddMonoidAlgebra
namespace KohenRecurrence

noncomputable section
abbrev Laurent (r p : ℕ) := AddMonoidAlgebra (ZMod p) (Fin r → ℤ)

lemma support_bound {r p : ℕ} (Q : Laurent r p) :
    ∃ M : ℕ, ∀ a ∈ Q.coeff.support, ∀ i : Fin r, (a i).natAbs ≤ M := by
  refine ⟨∑ a ∈ Q.coeff.support, ∑ i : Fin r, (a i).natAbs,?_⟩
  intro a ha i
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun a : Fin r → ℤ => ∑ i : Fin r, (a i).natAbs) (fun _ _ => Nat.zero_le _) ha)

lemma scaled_eq_zero {r : ℕ} (d M : ℕ) (hd : M<d) (a z : Fin r → ℤ)
    (h : d • a + z = 0) (hz : ∀ i, (z i).natAbs ≤ M) : a=0 := by
  funext i
  have hh := congrFun h i
  change (d:ℤ)*a i+z i=0 at hh
  have he : z i = -(d:ℤ)*a i := by linarith
  have hbound := hz i
  rw [he,Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_natCast] at hbound
  have hzero : (a i).natAbs=0 := by
    by_contra hne
    have hle : 1≤(a i).natAbs := by omega
    have := Nat.mul_le_mul_left d hle
    omega
  exact Int.natAbs_eq_zero.mp hzero

lemma scaled_constant_zero {r p : ℕ} [Fact p.Prime] (P Q : Laurent r p)
    (s M : ℕ) (hd : M<p^s) (hQ : ∀ a ∈ Q.coeff.support, ∀ i : Fin r, (a i).natAbs≤M)
    (hP : P.coeff 0=0) : (P^(p^s)*Q).coeff 0=0 := by
  classical
  let : CharP (Laurent r p) p := charP_of_injective_algebraMap
    (FaithfulSMul.algebraMap_injective (ZMod p) (Laurent r p)) p
  have hsum : P = ∑ a ∈ P.coeff.support, single a (P.coeff a) := by
    exact (sum_coeff_single P).symm
  conv_lhs => rw [hsum]
  rw [sum_pow_char_pow (p := p),Finset.sum_mul]
  simp only [coeff_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  rw [single_pow]
  rw [coeff_single_mul_apply,add_zero]
  by_cases hz : -((p^s) • a) ∈ Q.coeff.support
  · have h := scaled_eq_zero (p^s) M hd a (-((p^s) • a)) (by simp) (hQ _ hz)
    subst a
    simp [hP]
  · rw [Finsupp.notMem_support_iff.mp hz,mul_zero]

end
end KohenRecurrence
