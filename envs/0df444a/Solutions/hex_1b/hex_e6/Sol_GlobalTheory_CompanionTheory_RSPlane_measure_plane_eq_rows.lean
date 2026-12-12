-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSPlane.measure_plane_eq_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:44:27.423557+00:00
-- url     : https://prove2.me/submissions/c1862f54-1a57-46bd-948c-86bc3984fbca

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
import Theorems.hex_da.hex_76.Thm_GlobalTheory_CompanionTheory_RSPlane_cc_ne_zero
import Theorems.hex_63.hex_0a.Thm_GlobalTheory_CompanionTheory_RSPlane_lintegral_plane_measure_shells
import Theorems.hex_8e.hex_58.Thm_GlobalTheory_CompanionTheory_RSPlane_lintegral_push
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_99.hex_5b.Thm_GlobalTheory_Published_cc_ne_zero
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_e8.hex_08.Thm_GroundTheory_Global_IdeleClassLimit_smul_def
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RSPlane
theorem _root_.solution : Ad3.R.A2 → Ad3.R.A5 := by
  intro _ F _ _ _ _ _ _ ψ hψ _ _ m _ _
  refine ⟨cc F, cc_ne_zero, Measure.ext fun s hs => ?_⟩
  have hf : Measurable (s.indicator (1 : (Fin 2 → F) → ℝ≥0∞)) := measurable_one.indicator hs
  have h1 := lintegral_plane_measure_shells hψ m hf
  have h2 := lintegral_push m hf
  rw [lintegral_indicator_one hs] at h1 h2
  have e : (fun z : Fˣ => ENNReal.ofReal ((modulus (z : F) : ℝ) ^ 2)) = dens := rfl
  rw [Measure.smul_apply, e, h1, h2, ENNReal.smul_def, smul_eq_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [ENNReal.coe_mul]
  ring
end GlobalTheory.CompanionTheory.RSPlane
