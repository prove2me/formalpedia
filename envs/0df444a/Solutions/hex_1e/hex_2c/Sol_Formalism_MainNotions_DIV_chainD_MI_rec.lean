-- Prove2me | solution 1 for Formalism.MainNotions.DIV.chainD_MI_rec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:10:29.364649+00:00
-- url     : https://prove2.me/submissions/6bb0c343-6718-4921-b3ef-08bcdf43215f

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
import Theorems.hex_2f.hex_a3.Thm_Formalism_MainNotions_DIV_real_constant_hypothesis_of_lift
import Theorems.hex_e9.hex_2b.Thm_Formalism_MainNotions_DIV_rows_form_without_side_condition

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
theorem _root_.solution {D : D7} {T : ThetaX D} (X : Formalism.MainNotions.ZetaProductPairs.Loc D T)
    (W : Formalism.MainNotions.InnerProductFormulaField.LocC X)
    (p0 : Formalism.MainNotions.ZetaProductPairs.UnfoldingScalarUnitary X) (S6 : Formalism.MainNotions.InnerProductFormulaField.RealConstantStatement W) (a6 : Formalism.MainNotions.InnerProductFormulaField.RealConstantHypotheses W) (SMI : Formalism.MainNotions.ZetaProductPairs.MultiplicityOneStatement X)
    (Sc : Formalism.MainNotions.ZetaProductPairs.MultiplicityOneConditionalStatement X) (Sr : Formalism.MainNotions.ZetaProductPairs.MultiplicityOneBlocks X) :
    Formalism.MainNotions.InnerProductFormulaField.ArchimedeanFactorNonvanishing D T X ∧ Formalism.MainNotions.ZetaProductPairs.MultiplicityOneExplicit X ∧ RowsMultiplicityClosed X := by
  have p6 : Formalism.MainNotions.InnerProductFormulaField.ArchimedeanFactorNonvanishing D T X := S6 a6
  exact ⟨p6, SMI p0 (real_constant_hypothesis_of_lift X p6), rows_form_without_side_condition X (Sr (Sc p0)) p6⟩
end Formalism.MainNotions.DIV
