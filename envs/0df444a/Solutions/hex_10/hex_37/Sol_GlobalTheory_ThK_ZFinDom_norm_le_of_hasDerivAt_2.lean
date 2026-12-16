-- Prove2me | solution 2 for GlobalTheory.ThK.ZFinDom.norm_le_of_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T17:17:57.010492+00:00
-- url     : https://prove2.me/submissions/d3a69f5e-ad67-46eb-a69d-8ed70d6ece52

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
theorem _root_.solution {f f' : ℝ → ℂ} (hd : ∀ s, HasDerivAt f (f' s) s) (hc : Continuous f') {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : ‖f t‖ ≤ ‖f 0‖ + ∫ s in Set.Icc (-1 : ℝ) 1, ‖f' s‖ := by
  have hint : ∫ s in (0:ℝ)..t, f' s = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)
  have h1 : ‖f t‖ ≤ ‖f 0‖ + ‖f t - f 0‖ := by
    calc ‖f t‖ = ‖f 0 + (f t - f 0)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
  have h2 : ‖f t - f 0‖ ≤ ∫ s in Set.uIoc 0 t, ‖f' s‖ := by
    rw [← hint]; exact intervalIntegral.norm_integral_le_integral_norm_uIoc
  have h3 : ∫ s in Set.uIoc 0 t, ‖f' s‖ ≤ ∫ s in Set.Icc (-1:ℝ) 1, ‖f' s‖ := by
    apply MeasureTheory.setIntegral_mono_set
    · exact hc.norm.integrableOn_Icc
    · exact Filter.Eventually.of_forall (fun s => norm_nonneg _)
    · exact (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩)).eventuallyLE
  linarith
