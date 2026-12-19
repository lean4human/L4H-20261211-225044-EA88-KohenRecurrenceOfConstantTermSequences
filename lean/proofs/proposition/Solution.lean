import Target
import Frobenius

open AddMonoidAlgebra KohenRecurrence

theorem wishpool_solution : wishpool_target_prop := by
  intro r p hp P Q hP
  let : Fact p.Prime := ⟨hp⟩
  let red : AddMonoidAlgebra ℤ (Fin r → ℤ) →+* Laurent r p :=
    AddMonoidAlgebra.mapRingHom _ (Int.castRingHom (ZMod p))
  have hred (R : AddMonoidAlgebra ℤ (Fin r → ℤ)) (a : Fin r → ℤ) :
      (red R).coeff a = ((R.coeff a : ℤ):ZMod p) := by
    change (AddMonoidAlgebra.map (Int.castRingHom (ZMod p)).toAddMonoidHom R).coeff a = _
    rw [coeff_map]
    rfl
  let b : ℕ→ZMod p := fun n => ((P^n*Q).coeff 0 : ℤ)
  change Recurs b ↔ ∀ n, b n=0
  constructor
  · intro hb i
    obtain ⟨M,hM⟩ := support_bound ((red P)^i*red Q)
    obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt M hp.one_lt
    have hd : 0 < p^s := Nat.pow_pos hp.pos
    obtain ⟨j,hj,hdiv,hret⟩ := return_multiple b hb (i+1) (p^s) hd
    obtain ⟨t,ht⟩ := hdiv
    have htpos : 0<t := by
      by_contra h
      have he : t=0 := by omega
      rw [he,mul_zero] at ht
      omega
    have hzero : ((red P)^t).coeff 0=0 := by
      rw [← map_pow,hred]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hP t htpos)
    have hz := scaled_constant_zero ((red P)^t) ((red P)^i*red Q) s M hs hM hzero
    have he : ((red P)^j * (red P)^i*red Q).coeff 0=0 := by
      rw [ht,Nat.mul_comm,pow_mul,mul_assoc]
      exact hz
    have hn : b (j+i)=0 := by
      change ((P^(j+i)*Q).coeff 0 : ZMod p)=0
      rw [← hred,map_mul,map_pow,pow_add]
      exact he
    rw [hret i (by omega),hn]
  · intro hb i L
    refine ⟨1,by decide,?_⟩
    intro k hk
    rw [hb,hb]
