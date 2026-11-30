-- Prove2me | solution 1 for Formalism.MainNotions.DIV.real_size_hypotheses_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:58:48.713619+00:00
-- url     : https://prove2.me/submissions/ae17f013-0b88-43bf-a755-9aeb4515099d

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
import Theorems.hex_d1.hex_1d.Thm_Formalism_MainNotions_DIV_sumHkM_nonneg_rec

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
theorem _root_.solution (D : D7) (X : Formalism.MainNotions.InnerProductFormulaField.Loc D) (L : SizeData₂ D) (C : ℝ)
    (h1 : ∀ (μ : D.what₂.Tup) (j : ℕ), 1 ≤ j → j ≤ D.R.m → ∀ π,
      |Real.log (X.LsS μ j π).re - Real.log (X.dFin D.R.r).re| ≤ C * D.R.f * (D.R.nV : ℝ) ^ 2 * Formalism.MainNotions.InnerProductFormulaField.Lp D L)
    (h2 : ∀ j, 1 ≤ j → j ≤ D.R.m →
      |Real.log (X.ZSbR j) - Formalism.MainNotions.InnerProductFormulaField.sumHk D j| ≤ C * D.R.f * (D.R.nV : ℝ) ^ 2 * Formalism.MainNotions.InnerProductFormulaField.Lp D L)
    (h3 : ∀ j, 1 ≤ j → j ≤ D.R.m →
      |Real.log (X.cSb j * X.massSb j)| ≤ C * D.R.f * (D.R.nV : ℝ) ^ 2 * Formalism.MainNotions.InnerProductFormulaField.Lp D L) :
    Formalism.MainNotions.InnerProductFormulaField.admS D X L C :=
  ⟨h1, h2, h3, fun j hj _ => sumHkM_nonneg_rec D j hj⟩
end Formalism.MainNotions.DIV
