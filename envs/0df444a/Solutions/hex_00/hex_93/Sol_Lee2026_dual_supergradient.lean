-- Prove2me | solution 1 for Lee2026.dual_supergradient
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T15:12:29.219242+00:00
-- url     : https://prove2.me/submissions/c4bc0ad1-7b91-4a91-842e-45fd55f82022

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib
open Lee2026

open RealInnerProductSpace

theorem solution {d n : ℕ} (X0 : Finset (EuclideanSpace ℝ (Fin n))) (hX0 : X0.Nonempty) (c : EuclideanSpace ℝ (Fin n))
    (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} {xb : EuclideanSpace ℝ (Fin n)} (hxb : xb ∈ X0)
    (hmin : ∀ x ∈ X0, ⟪c, xb⟫ - ⟪y, E xb⟫ ≤ ⟪c, x⟫ - ⟪y, E x⟫) (y' : EuclideanSpace ℝ (Fin d)) :
    dualFun X0 hX0 c E h y' ≤ dualFun X0 hX0 c E h y + ⟪y' - y, h - E xb⟫ := by
  have h1 : X0.inf' hX0 (fun x => ⟪c, x⟫ - ⟪y', E x⟫) ≤ ⟪c, xb⟫ - ⟪y', E xb⟫ :=
    Finset.inf'_le (fun x => ⟪c, x⟫ - ⟪y', E x⟫) hxb
  have h2 : X0.inf' hX0 (fun x => ⟪c, x⟫ - ⟪y, E x⟫) = ⟪c, xb⟫ - ⟪y, E xb⟫ :=
    le_antisymm (Finset.inf'_le (fun x => ⟪c, x⟫ - ⟪y, E x⟫) hxb) (Finset.le_inf' _ _ hmin)
  unfold dualFun
  rw [h2]
  have e : ⟪y' - y, h - E xb⟫ = ⟪y', h⟫ - ⟪y', E xb⟫ - ⟪y, h⟫ + ⟪y, E xb⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  rw [e]; linarith


