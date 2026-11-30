-- Prove2me | solution 1 for Formalism.MainNotions.DIV.chainD_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:18:01.597748+00:00
-- url     : https://prove2.me/submissions/54182627-ad4a-4cd3-aeb1-1d5825c81096

import Mathlib
import Definitions.hex_26.hex_14.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_ParahoricIdxZ
import Definitions.hex_5b.hex_e3.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumConjInv
import Definitions.hex_b6.hex_5a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DatumBlockEigen
import Definitions.hex_48.hex_3a.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_LemmaU
import Definitions.hex_88.hex_a6.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_UMultOne
import Definitions.hex_d3.hex_ec.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_FamilyAuxiliaryPrimeSize
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_cc.hex_31.Def_Formalism_SharpRestriction_Divisibility_KudlaSiegelWeil
import Definitions.hex_07.hex_2e.Def_Formalism_SharpRestriction_Divisibility_CanonicalTranslateJets
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_14.hex_c9.Def_Formalism_SharpRestriction_Divisibility_GoodPartEigenspaceKernelSplitting
import Definitions.hex_82.hex_ea.Def_Formalism_DoubleCosetMeasures_StatementV
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_7a.hex_d4.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_FreeFamilyOfLeavesAndAdmissible
import Theorems.hex_87.hex_e2.Thm_Formalism_MainNotions_DIV_constant_free_items_of_parts
import Theorems.hex_1e.hex_2c.Thm_Formalism_MainNotions_DIV_chainD_MI_rec
import Theorems.hex_f5.hex_a0.Thm_Formalism_MainNotions_DIV_division_chain_lift_recursive
import Theorems.hex_4b.hex_e9.Thm_Formalism_MainNotions_DIV_chain_divisor_recursion_levels

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions Formalism.BasicNotions.TH MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.DIV
theorem _root_.solution (D : D7) (L : SizeData₂ D) (Z : DivX D) (T : ThetaX D) (A : ProvA) (G : Formalism.MainNotions.product_first_zeroth_parts.Th22 D)
    (X19 : Formalism.MainNotions.ZetaProductPairs.Loc D T) (X20 : Formalism.MainNotions.InnerProductFormulaField.Loc D) {Am : AmbForm D (RowSide.sharp D)}
    (X36 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Loc D Am) (K : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Consts)
    (Csz Ksz C Ch Ch' : ℝ)
    (S46 : Formalism.MainNotions.SchurIrreducible.IntegralityGoodReduction A) (S19 : Formalism.MainNotions.ZetaProductPairs.ConstantFreeStatements Z G X19) (S19m : Formalism.MainNotions.ZetaProductPairs.MultiplicityOneStatement X19)
    (twenty_words_le_b : Formalism.MainNotions.InnerProductFormulaField.Stmt D Z T A X20)
    (S20z : Formalism.MainNotions.InnerProductFormulaField.SizesStatement D Z T A X20 L Csz Ksz) (W19 : Formalism.MainNotions.InnerProductFormulaField.LocC X19) (S20s : Formalism.MainNotions.InnerProductFormulaField.RealConstantStatement W19)
    (a6 : Formalism.MainNotions.InnerProductFormulaField.RealConstantHypotheses W19)
    (S36 : Formalism.MainNotions.AbsolutelyIrreducibleSpan.Stmt D L Z X36 K C Ch Ch')
    (hV : Formalism.MainNotions.PrimeDegreeVariant.ThetaUpInV0 D) (h3 : Formalism.MainNotions.PrimeDegreeVariant.ExactRowOccurrence D)
    (locP_compan_le : Formalism.MainNotions.SchurIrreducible.AdmA A) (hT : Formalism.MainNotions.ZetaProductPairs.Tied X19) (link_brest_alt₂ : MultiplicityLeaves T G) (h5k : Formalism.MainNotions.ZetaProductPairs.HeckeKernelCommutation D)
    (hW : Formalism.MainNotions.ZetaProductPairs.WtHyp T) (hR : Formalism.MainNotions.InnerProductFormulaField.TieRowTyp T) (hl : DV.LamDef D) (hk : DV.KapRBase Z)
    (hg : Formalism.MainNotions.InnerProductFormulaField.GapHyp T) (lintegral_lt_top_of_thetaIP_ne : LiftLeaves D Z T A X20) (hC : 0 ≤ Csz) (hS : Formalism.MainNotions.InnerProductFormulaField.admS D X20 L Csz)
    (hLp0 : 0 ≤ Formalism.MainNotions.InnerProductFormulaField.Lp D L) (hLp : Formalism.MainNotions.InnerProductFormulaField.Lp D L ≤ Ksz * L.La)
    (hsz : 3 * Csz * Ksz * (D.R.f : ℝ) * (D.R.N D.R.m : ℝ) ^ 2 * L.La ≤ L.sc.b)
    (hA36 : X36.ar = A) (hG : Formalism.MainNotions.AbsolutelyIrreducibleSpan.HypGap D X36) (locJunk_chart : SquareLeaves D L Z X36 K) :
    ConstantFreeMultiplicityItems Z X19 ∧ Formalism.MainNotions.InnerProductFormulaField.ArchimedeanFactorNonvanishing D T X19 ∧ Formalism.MainNotions.ZetaProductPairs.MultiplicityOneExplicit X19 ∧ RowsMultiplicityClosed X19 ∧
      Formalism.MainNotions.InnerProductFormulaField.aux₃ D Z T X20 ∧ Formalism.MainNotions.InnerProductFormulaField.RallisSizeBound D L (3 * Csz) ∧
      Formalism.MainNotions.InnerProductFormulaField.LogEigenvalueLowerBound D L (3 * Csz * Ksz) ∧ Formalism.MainNotions.AbsolutelyIrreducibleSpan.aux₃ D L X36 C Ch Ch' := by
  have hAR : ArchimedeanTheoremFiveParts A := S46 locP_compan_le
  obtain ⟨sFF, sL1, IsSettingL2, sL4, s0, sRE, sINT, sc, sr⟩ := S19
  have pF := constant_free_items_of_parts Z G X19 sFF sL1 IsSettingL2 sL4 s0 sRE sINT hT link_brest_alt₂ h5k
  obtain ⟨pS6, pMI, pRows⟩ := chainD_MI_rec X19 W19 pF.2.2.2.2.1 S20s a6 S19m sc sr
  obtain ⟨p20, pz, p6⟩ := division_chain_lift_recursive D L Z T A X20 Csz Ksz hAR.1 pF.2.1 pF.2.2.1 twenty_words_le_b S20z hV h3 hW hR hl hk hg lintegral_lt_top_of_thetaIP_ne
    hC hS hLp0 hLp
  exact ⟨pF, pS6, pMI, pRows, p20, pz, p6,
    chain_divisor_recursion_levels D L Z X20 X36 K _ C Ch Ch' S36 (by rw [hA36]; exact hAR) p20.2.1 p20.2.2.1 p20.2.2.2.2.2.2 p6 hk
      hsz hG locJunk_chart⟩
end Formalism.MainNotions.DIV
