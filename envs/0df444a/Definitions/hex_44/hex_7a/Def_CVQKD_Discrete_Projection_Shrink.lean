-- Prove2me | Definitions.hex_44.hex_7a.Def_CVQKD_Discrete_Projection_Shrink
-- name    : CVQKD_Discrete_Projection_Shrink
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:25.603733+00:00
-- url     : https://prove2.me/theorems/447a9dcf-be7c-54c4-a7a9-e1bf2ef4fa7d
-- title:
--   CVQKD definitions for Discrete / Projection / Shrink
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Projection.Shrink` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `shrink`, `shrink_id`, `shrink_mass`, `shrink_mul`, `shrink_range` (5 declarations in total).
--
--   Mathematically, these definitions belong to the filtered-wave projections, trace bounds, thermal/filter test criteria, and witness extraction layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Projection.Shrink` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Projection/Shrink.lean#L19-L37

import Definitions.hex_95.hex_94.Def_CVQKD_Discrete_Assembly_Coefficient
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_38.hex_af.Def_CVQKD_Discrete_Assembly_Pointwise

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

/-- Inversion outside the unit ball. An array of squared mass m is
scaled in amplitude by 1/max(1,m). This is a global comparison device. -/
def shrink (m : ℝ) : ℝ := (max 1 m)⁻¹

theorem shrink_range (x : ℝ) : 0 < shrink x ∧ shrink x ≤ 1 := by
  have hx : 1 ≤ max 1 x := le_max_left _ _
  exact ⟨inv_pos.mpr (lt_of_lt_of_le zero_lt_one hx),inv_le_one_of_one_le₀ hx⟩

theorem shrink_id {x : ℝ} (hx : x ≤ 1) : shrink x = 1 := by
  rw [shrink,max_eq_left hx,inv_one]

theorem shrink_mul (x : ℝ) : shrink x * x = min 1 x := by
  rcases le_total x 1 with h|h
  · rw [shrink_id h,one_mul,min_eq_right h]
  · rw [shrink,max_eq_right h,inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one h).ne',min_eq_left h]

theorem shrink_mass (x : ℝ) : (shrink x)^2 * x ≤ 1 := by
  rw [pow_two,mul_assoc,shrink_mul]
  exact (mul_le_of_le_one_right (shrink_range x).1.le (min_le_left _ _)).trans (shrink_range x).2

end CVQKD.Discrete


