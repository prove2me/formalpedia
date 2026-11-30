-- Prove2me | Definitions.hex_fb.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereHeightUniform
-- name    : GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereHeightUniform
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:25:17.957843+00:00
-- url     : https://prove2.me/theorems/fbbcf505-9306-4d8a-850e-99fc75c44fd5
-- title:
--   PSphere Height Uniform
-- statement:
--   Definitions and structural lemmas for PSphere Height Uniform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PSphereHeightUniform.lean

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_49.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsIntervalMoments
import Definitions.hex_47.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSpherePowerMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
instance SphereHeightUniform.isFiniteMeasure_sphereMeasure : IsFiniteMeasure sphereMeasure := by
  unfold sphereMeasure
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  have h0 : (volume : Measure E3).toSphere Set.univ ≠ 0 := by
    rw [Ne, Measure.measure_univ_eq_zero]
    exact Measure.toSphere_ne_zero _
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr h0)) (measure_lt_top _ _)
end
end GroundTheory.Heights₂.Heights.FlagBundles


