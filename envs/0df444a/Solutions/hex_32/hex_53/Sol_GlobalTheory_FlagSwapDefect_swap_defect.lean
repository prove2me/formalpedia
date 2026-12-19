-- Prove2me | solution 1 for GlobalTheory.FlagSwapDefect.swap_defect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T13:47:00.83574+00:00
-- url     : https://prove2.me/submissions/ab03ed7b-548d-45b4-9d6c-0ed9720142aa

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_68.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricCombEquiv
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagVarietyGradedLinesIsometricStatement
import Definitions.hex_99.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreeEqFlagDegreeStatement
import Definitions.hex_57.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSymmetricImpliesSwapFlagStatement
import Definitions.hex_bf.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapIdentityFromRegularBaseStatement
import Definitions.hex_ac.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericDegreePullbackFormulaStatement
import Definitions.hex_d5.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithCalcSwapRegularStatement
import Definitions.hex_2c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialIdentityStatement
import Definitions.hex_3f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockPointHarmonicDegreeFlag
import Definitions.hex_b8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarFlagZ
import Theorems.hex_4b.hex_4d.Thm_GlobalTheory_FlagSwapDefect_polar_flagZ
import Theorems.hex_da.hex_d7.Thm_Formalism_BranchingDeterminantCap_BsForm_eq_zero
import Theorems.hex_77.hex_d4.Thm_Formalism_L2_Col_IsFrameMod_eq_zero
import Theorems.hex_c9.hex_40.Thm_Formalism_MainNotions_Lnk_Mod_hAD
import Theorems.hex_44.hex_ef.Thm_GlobalTheory_BlockPoint_homog_swapG
import Theorems.hex_91.hex_8b.Thm_GlobalTheory_Cartier_CartierDiv_Eff_eq_zero
import Theorems.hex_7c.hex_c4.Thm_GlobalTheory_Cartier_CartierDiv_VanishesOn_eq_zero
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_c7.hex_54.Thm_GlobalTheory_FlagZ_IsHh_eq_zero
import Theorems.hex_19.hex_e6.Thm_GlobalTheory_HasQExpansion_eq_zero
import Theorems.hex_0a.hex_0d.Thm_GlobalTheory_KS_Sym_Der_eq_zero
import Theorems.hex_21.hex_b1.Thm_GlobalTheory_LogDR_IsNabla_eq_zero
import Theorems.hex_62.hex_af.Thm_GlobalTheory_PsiCompare_LevelOneEq_eq_zero
import Theorems.hex_94.hex_e7.Thm_GlobalTheory_T_arith_calc_swap_regular
import Theorems.hex_f3.hex_09.Thm_GlobalTheory_T_block_point_harmonic_degree_flag
import Theorems.hex_da.hex_ee.Thm_GlobalTheory_T_flag_variety_graded_lines_isometric
import Theorems.hex_86.hex_42.Thm_GlobalTheory_T_generic_degree_eq_flag_degree
import Theorems.hex_8d.hex_d1.Thm_GlobalTheory_T_generic_degree_pullback_formula
import Theorems.hex_27.hex_9f.Thm_GlobalTheory_T_swap_identity_from_regular_base
import Theorems.hex_13.hex_c1.Thm_GlobalTheory_T_swap_symmetric_implies_swap_flag
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published GlobalTheory.FlagForm
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt GlobalTheory.CovTest.SwapZ GlobalTheory.BlockPoint
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FlagSwapDefect
namespace GlobalTheory.FlagSwapDefect
theorem _root_.solution : ArCalc → RegularAlteration → GlobalTheory.CovTop.Hypotheses2 → GlobalTheory.Published.ArDegree → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (hh : Pol ι N →ₗ[ℝ] ℝ), GlobalTheory.FlagZ.IsHh ι N hh → ∀ (τ σ : ι) (a b : Fin N), (b : ℕ) = a + 1 → ∀ Q : Pol ι N, Q.IsHomogeneous (dimFl ι N - 1) → hh (pSum τ 2 * rename (swapAt σ a b) Q) - formDeg (bcForm τ * toForm (rename (swapAt σ a b) Q)) = -(hh (pSum τ 2 * Q) - formDeg (bcForm τ * toForm Q)) := by
  intro hAr hRA hP hAD ι _ _ N hh H τ σ a b hab Q hQ
  have hS2 : Swap2 swapG := GlobalTheory.T.swap_identity_from_regular_base hAr hRA GlobalTheory.T.generic_degree_pullback_formula swapG (GlobalTheory.T.arith_calc_swap_regular hAr)
  have hSF : SwapFl swapG := GlobalTheory.T.swap_symmetric_implies_swap_flag hAr swapG homog_swapG hS2
  exact GlobalTheory.T.block_point_harmonic_degree_flag ι N hh (fun P d hd hP => H.eq_zero hd hP) τ σ a b hab
    (fun k M => polar_flagZ GlobalTheory.T.flag_variety_graded_lines_isometric (GlobalTheory.T.generic_degree_eq_flag_degree hP hAD) hSF ι N hh H σ a b hab k M) Q hQ
end GlobalTheory.FlagSwapDefect
