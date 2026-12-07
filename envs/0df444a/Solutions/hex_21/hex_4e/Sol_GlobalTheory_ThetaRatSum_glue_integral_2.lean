-- Prove2me | solution 2 for GlobalTheory.ThetaRatSum.glue_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:27:08.879669+00:00
-- url     : https://prove2.me/submissions/1bd6d53f-e5ba-4dc4-89ba-d2553eb0cee7

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_e1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAdelicAddCharApplyEqAdelicCharStatement
import Definitions.hex_01.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDiagonalCoordsEqPosMulAdeleHaarStatement
import Definitions.hex_b5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzRestrictTranslatedDiagonalMemStatement
import Definitions.hex_7a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummablePartialFourierAdelicSchwartzRationalPairStatement
import Definitions.hex_d0.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumDiagonalIntegralRationalHeisenberg
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_83.hex_1e.Thm_GlobalTheory_T_integral_diagonalCoords_eq_pos_mul_adeleHaar
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct
open scoped FourierTransform
noncomputable section
open GlobalTheory GlobalTheory.ThetaRatSum
open MeasureTheory GroundTheory.Automorphic.GJMatrix
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.ThetaRatSum
theorem _root_.solution : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ H : (κ → AF F) → ℂ,
    (Integrable (fun p => H (GlobalTheory.DiagForm.glue p)) (GlobalTheory.DiagForm.mu F κ) ↔ Integrable H (adeleMeasurePi F)) ∧
    ∫ p, H (GlobalTheory.DiagForm.glue p) ∂(GlobalTheory.DiagForm.mu F κ) = c₀ * ∫ t, H t ∂(adeleMeasurePi F) := GlobalTheory.T.integral_diagonalCoords_eq_pos_mul_adeleHaar F κ
end GlobalTheory.ThetaRatSum
