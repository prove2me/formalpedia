-- Prove2me | solution 1 for PI.WBL.NIS.intG_of_lint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:17:29.162719+00:00
-- url     : https://prove2.me/submissions/59695252-9c00-402c-9a18-7d198abb953c

import Definitions.hex_2a.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdSm
import Definitions.hex_3a.hex_4f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DoubleBoundAndExtensionOfSmooth
import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Definitions.hex_6d.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPi
import Definitions.hex_b8.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvGrp
import Definitions.hex_23.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvSig
import Definitions.hex_91.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvPsi
import Definitions.hex_34.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdSet
import Theorems.hex_38.hex_18.Thm_PI_WBL_NIS_gN_cont
import Theorems.hex_91.hex_0f.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_continuous_of
import Theorems.hex_cd.hex_d7.Thm_PI_WUN_continuous_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.WBL PI.WBL.NIS
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.FSW Formalism.MainNotions.InverseNormDecayBounds Formalism.MainNotions.BridgeLemma₄
variable {k r : ℕ}
namespace PI.WBL.NIS
theorem _root_.solution {μ : Measure (Mt k r)} {A : ℝ}
    (h : ∫⁻ x : Mt k r, ENNReal.ofReal (Formalism.FourierDecayAlt.B.gN (Matrix.of x) ^ (-A)) ∂μ < ∞) :
    Integrable (fun x : Mt k r => Formalism.FourierDecayAlt.B.gN (Matrix.of x) ^ (-A)) μ := by
  have h1 : Continuous (fun x : Mt k r => Formalism.FourierDecayAlt.B.gN (Matrix.of x)) := gN_cont.comp PI.WUN.continuous_of
  have h0 : ∀ x : Mt k r, 0 ≤ Formalism.FourierDecayAlt.B.gN (Matrix.of x) ^ (-A) := fun x =>
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  refine ⟨(h1.measurable.pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)]
  exact h
end PI.WBL.NIS
