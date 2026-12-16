-- Prove2me | solution 1 for GlobalTheory.ThK.ZFinDom.norm_le_of_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:00:24.653265+00:00
-- url     : https://prove2.me/submissions/5f3572fc-5e0e-466e-acd9-88835944da80

import Mathlib
import Definitions.hex_b3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombRSingleNil
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilConvergenceOfKernelStatement
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_33.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativePreservesPolynomialStatement
import Definitions.hex_7e.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeAlongLineStatement
import Definitions.hex_31.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHaarRightInvariantStatement
import Definitions.hex_88.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegrableOnFundamentalDomainMulRight
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLineDerivativeDominated
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.FiniteLevelDerivatives
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ZFinDom
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.ZFinDom
theorem _root_.solution {f f' : ℝ → ℂ} (hd : ∀ s, HasDerivAt f (f' s) s) (hc : Continuous f') {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : ‖f t‖ ≤ ‖f 0‖ + ∫ s in Set.Icc (-1 : ℝ) 1, ‖f' s‖ := by
  have hI : ∫ s in (0 : ℝ)..t, f' s = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)
  have h1 : ‖f t‖ ≤ ‖f 0‖ + ‖∫ s in (0 : ℝ)..t, f' s‖ := by
    rw [hI]
    calc ‖f t‖ = ‖f 0 + (f t - f 0)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have h2 : ‖∫ s in (0 : ℝ)..t, f' s‖ ≤ ∫ s in Set.uIoc 0 t, ‖f' s‖ :=
    intervalIntegral.norm_integral_le_integral_norm_uIoc
  have h3 : ∫ s in Set.uIoc 0 t, ‖f' s‖ ≤ ∫ s in Set.Icc (-1 : ℝ) 1, ‖f' s‖ := by
    refine setIntegral_mono_set (hc.norm.integrableOn_Icc) (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    refine Filter.Eventually.of_forall fun s (hs : s ∈ Set.uIoc 0 t) => ?_
    show s ∈ Set.Icc (-1 : ℝ) 1
    rw [Set.mem_uIoc] at hs
    obtain ⟨ht₁, ht₂⟩ := ht
    rw [Set.mem_Icc]
    rcases hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> constructor <;> linarith
  linarith
end GlobalTheory.ThK.ZFinDom
