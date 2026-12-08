-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwFinM.ev_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T17:07:31.780755+00:00
-- url     : https://prove2.me/submissions/c26b9b1f-6538-4c09-bbc3-a42fc5ecbfbf

import Definitions.hex_04.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_SchrodingerMatching_PsiPlaces
import Definitions.hex_f3.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MultiplicityLevelFormula
import Definitions.hex_1a.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueRingStructure
import Definitions.hex_07.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedFiniteIntegralStatement
import Definitions.hex_ac.hex_a3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_FockLatticeHeights_IntAtEventually

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open MeasureTheory NumberField IsDedekindDomain
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwFinM
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SwFinM
theorem _root_.solution (y : HeckeCharacterZeroLocus.SiegelWeilU.AF F) :
    ∀ᶠ v in Filter.cofinite, HeckeCharacterZeroLocus.SiegelWeilU.evalV F v (HeckeCharacterZeroLocus.SiegelWeilU.sndA F y) ∈ v.adicCompletionIntegers F :=
  (HeckeCharacterZeroLocus.SiegelWeilU.sndA F y).2
end GlobalTheory.CompanionTheory.SwFinM
