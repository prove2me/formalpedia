-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocCmp.tr_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:05:01.082858+00:00
-- url     : https://prove2.me/submissions/58442566-4da4-485b-98ff-b9facb201bcc

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
import Theorems.hex_be.hex_51.Thm_CrystallineSemistableComparison_P_prism
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R] {D D' P P' : Type 1} [Category.{0} D] [Category.{0} D'] [Category.{0} P] [Category.{0} P']
  {F : D ⥤ ModuleCat.{0} R} {F' : D' ⥤ ModuleCat.{0} R}
namespace GlobalTheory.CompanionTheory.LocCmp
theorem _root_.solution (m₀ : CH.Mor F F' (RingHom.id R)) (L : P ⥤ D) (L' : P' ⥤ D') (K : P' ⥤ P) (η : K ⋙ L ⟶ L' ⋙ m₀.G)
    (n : ℕ) (x : CH.H F n) :
    (tr m₀ L L' K η).pull n ((CH.Mor.restrict F L).pull n x) = (CH.Mor.restrict F' L').pull n (m₀.pull n x) := by
  rw [← (CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id R) (CH.Mor.restrict F L) (tr m₀ L L' K η) n x).1,
    ← (CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id R) m₀ (CH.Mor.restrict F' L') n x).1]
  exact CrystallineSemistableComparison.P.prism _ _ η (fun _ _ => rfl) n x
end GlobalTheory.CompanionTheory.LocCmp
