-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.s3dx1S_Fm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:34:19.858074+00:00
-- url     : https://prove2.me/submissions/37536b6e-dd9b-4a9f-aeb3-d6ae9e028966

import Definitions.hex_43.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_IntegrableGNRpowOfLintegralLtTop
import Definitions.hex_65.hex_30.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_DecayZeroRight_NormDec
import Definitions.hex_c0.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_UnitNorm_UnrealifyRealify
import Definitions.hex_bf.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_GrowthSphericalBound
import Theorems.hex_10.hex_1c.Thm_Formalism_FourierDecayAlt_P_s3dx1S_gNc
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.QuantumDeterminants
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution (A : ℝ) : Measurable (haarCompactGrowthDensity (k := k) (r := r) A) := by
  unfold haarCompactGrowthDensity
  exact ENNReal.measurable_ofReal.comp ((s3dx1S_gNc (k := k) (r := r)).measurable.pow_const (-A))
end Formalism.FourierDecayAlt.P
