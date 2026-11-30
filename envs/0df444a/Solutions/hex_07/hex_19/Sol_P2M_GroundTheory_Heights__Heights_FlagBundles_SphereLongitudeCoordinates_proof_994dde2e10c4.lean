-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_proof_994dde2e10c4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:17:41.734398+00:00
-- url     : https://prove2.me/submissions/de412ec9-089c-4f20-8c5a-93efc0609555

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_aa.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_StatementsSphereLongitude
import Definitions.hex_03.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereLongitudeCoordinates
import Theorems.hex_64.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_continuous_spherePoint_a04668be851a
import Theorems.hex_fe.hex_44.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereLongitudeCoordinates_toSphere_map_d5c219628862

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory Set
open scoped ENNReal Pointwise
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace SphereLongitudeCoordinates
theorem _root_.solution : SphereLongitudeCoordinates.Statement := by
  have hc := SphereLongitudeCoordinates.continuous_spherePoint
  have hM := SphereLongitudeCoordinates.toSphere_map
  have huniv : (volume : Measure E3).toSphere univ = ENNReal.ofReal (4 * Real.pi) := by
    have := congrArg (fun μ : Measure E3 => μ univ) hM
    beta_reduce at this
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
      Measure.map_apply hc.measurable MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at this
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioc,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  unfold SphereLongitudeCoordinates.Statement sphereMeasure
  rw [Measure.map_smul, hM, huniv]
end SphereLongitudeCoordinates
end GroundTheory.Heights₂.Heights.FlagBundles
