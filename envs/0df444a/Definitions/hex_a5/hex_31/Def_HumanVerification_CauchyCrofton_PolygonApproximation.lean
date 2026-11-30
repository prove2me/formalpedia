-- Prove2me | Definitions.hex_a5.hex_31.Def_HumanVerification_CauchyCrofton_PolygonApproximation
-- name    : HumanVerification_CauchyCrofton_PolygonApproximation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T16:26:29.257156+00:00
-- url     : https://prove2.me/theorems/a531d5a2-8ea6-50df-a8df-133061b6208a
-- title:
--   Polygon Approximation
-- statement:
--   Definitions and structural lemmas for Polygon Approximation, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonApproximation.lean

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace HumanVerification.CauchyCrofton
def uniformAngles (M : ℕ) (hM : 5 ≤ M) : AngleSystem where
  m := M
  θ := fun j => (j : ℝ) * (2 * Real.pi / M)
  strictMono := by
    have hMpos : (0 : ℝ) < M := by
      have : (0 : ℕ) < M := by omega
      exact_mod_cast this
    intro j k hjk
    have : (j : ℝ) < (k : ℝ) := by exact_mod_cast hjk
    have hpos : 0 < 2 * Real.pi / M := by positivity
    exact mul_lt_mul_of_pos_right this hpos
  period := by
    have hMpos : (0 : ℝ) < M := by
      have : (0 : ℕ) < M := by omega
      exact_mod_cast this
    intro j
    push_cast
    field_simp
  gap_lt := by
    have hMpos : (0 : ℝ) < M := by
      have : (0 : ℕ) < M := by omega
      exact_mod_cast this
    have hM5 : (5 : ℝ) ≤ M := by exact_mod_cast hM
    intro j
    have hpi := Real.pi_pos
    push_cast
    rw [show ((j : ℝ) + 1) * (2 * Real.pi / M) - (j : ℝ) * (2 * Real.pi / M)
        = 2 * Real.pi / M by ring]
    rw [div_lt_iff₀ hMpos]
    nlinarith
end HumanVerification.CauchyCrofton


