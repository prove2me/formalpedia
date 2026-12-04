-- Prove2me | solution 1 for ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal.int_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T17:34:02.002572+00:00
-- url     : https://prove2.me/submissions/9529abed-2863-4a0a-ae96-5d7d5b0b1212

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_af.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneCosetOfIsTensor
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumOKEx
import Definitions.hex_7e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingTermCoefEqResidueCardZpow
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_e2.hex_fa.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAtOfSubsingleton
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_e1.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BandMono
import Definitions.hex_a3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherBis
import Definitions.hex_7d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherTer
import Definitions.hex_56.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherMore
import Definitions.hex_f9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteCoefficientBound
import Theorems.hex_1a.hex_d1.Thm_ResidueCardinalityNilpotence_GlobalTheory_CompanionTheory_VolVal_intM_mul
import Theorems.hex_b8.hex_b9.Thm_ResidueCardinalityNilpotence_GlobalTheory_CompanionTheory_VolVal_intM_one
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_9f.hex_52.Thm_GlobalTheory_SplitHecke_intM_one
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_StepData_MaxM_intM
import Theorems.hex_df.hex_d2.Thm_GlobalTheory_StepData_intM_one
import Theorems.hex_09.hex_82.Thm_GlobalTheory_UnipVol_smul_mem_of_pow
import Theorems.hex_5a.hex_7a.Thm_PI_KLW_Unimod_add_mem
import Theorems.hex_83.hex_e8.Thm_PI_KLW_Unimod_sub_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ResidueCardinalityNilpotence
open GlobalTheory.SumSize GlobalTheory.RowClaim
noncomputable section
open ResidueCardinalityNilpotence.GlobalTheory ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.RootEx GlobalTheory.FunObj ValuativeRel Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {ι : Type} [Fintype ι] [DecidableEq ι]
namespace ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal
theorem _root_.solution {g : GL ι k} {d m : ℕ} (hν : (g.val - 1) ^ d = 0) (h0 : (m : k) ≠ 0) (hm : ((m : k))⁻¹ ∈ 𝒪[k])
    (hg : (g ^ m).val ∈ intM k ι) : g.val ∈ intM k ι := by
  have h1 := GlobalTheory.UnipVol.smul_mem_of_pow (A := Matrix ι ι k) (V := Matrix ι ι k) (intM k ι) (g.val - 1) hν m
    (fun x hx i j => by
      have e : x i j = ((m : k))⁻¹ * ((m • x) i j) := by
        rw [Matrix.smul_apply, nsmul_eq_mul, inv_mul_cancel_left₀ h0]
      rw [e]
      exact mul_mem hm (hx i j))
    (fun x hx => by
      have e : (1 + (g.val - 1)) ^ m = (g ^ m).val := by
        rw [add_sub_cancel, Units.val_pow_eq_pow_val]
      rw [e, smul_eq_mul, sub_mul, one_mul]
      exact (intM k ι).sub_mem (intM_mul hg hx) hx)
    1 intM_one
  have h2 := (intM k ι).add_mem h1 intM_one
  rw [smul_eq_mul, mul_one, sub_add_cancel] at h2
  exact h2
end ResidueCardinalityNilpotence.GlobalTheory.CompanionTheory.VolVal
