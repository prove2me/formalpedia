-- Prove2me | solution 1 for GlobalTheory.RegSSClass.charpoly_eq_of_isConj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:25:21.583888+00:00
-- url     : https://prove2.me/submissions/c0707a23-f45b-4f0d-b888-e89ab13bfbea

import Mathlib
set_option autoImplicit false

theorem solution {K : Type} [Field K] {n : ℕ} {G : Subgroup (GL (Fin n) K)} {a b : G}
    (h : IsConj a b) : b.1.1.charpoly = a.1.1.charpoly := by
  obtain ⟨c, hc⟩ := h
  have h2 : (c : GL (Fin n) K) * a = b * c := congrArg Subtype.val hc.eq
  generalize (c : GL (Fin n) K) = C at h2
  generalize (a : GL (Fin n) K) = A at h2 ⊢
  generalize (b : GL (Fin n) K) = B at h2 ⊢
  have h3 : B = C * A * C⁻¹ := by rw [h2, mul_inv_cancel_right]
  subst h3
  rw [Units.val_mul, Units.val_mul]
  rw [Matrix.coe_units_inv]
  exact Matrix.charpoly_units_conj C (A : Matrix (Fin n) (Fin n) K)
