-- Prove2me | solution 2 for ReciprocityTheory.MultiplicativeHeights.continuous_sphereMap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:42:54.889091+00:00
-- url     : https://prove2.me/submissions/364af3a6-48de-4748-9116-c02708a59342

import Definitions.hex_12.hex_4b.Def_ReciprocityTheory_SemistableReduction_SphereLogIntegrableStatement
import Definitions.hex_a4.hex_43.Def_ReciprocityTheory_SemistableReduction_MeasurePreservingSphereMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open MeasureTheory Metric
open scoped Pointwise
theorem solution {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n)) :
    Continuous (sphereMap U) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold sphereMap; first | fun_prop | continuity | measurability | simp_all | aesop)
