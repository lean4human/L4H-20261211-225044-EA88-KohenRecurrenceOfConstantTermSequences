import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (r p : ℕ), Nat.Prime p →
    ∀ (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ)),
      (∀ n : ℕ, 0 < n → (p : ℤ) ∣ (P ^ n).coeff 0) →
      let b : ℕ → ZMod p := fun n => ↑((P ^ n * Q).coeff 0)
      (∀ i length : ℕ, ∃ j : ℕ, 0 < j ∧
        ∀ k : ℕ, k < length → b (i + k) = b (i + j + k)) ↔
        ∀ n : ℕ, b n = 0
