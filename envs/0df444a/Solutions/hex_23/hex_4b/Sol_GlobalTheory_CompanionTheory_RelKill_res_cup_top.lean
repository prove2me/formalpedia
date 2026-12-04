-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RelKill.res_cup_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:51:37.280565+00:00
-- url     : https://prove2.me/submissions/9e3a19d1-354f-483d-85be-87d3758ab8f8

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_30.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormConsMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT CrystallineSemistableComparison.Onto
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelKill
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
  {F₁ F₂ F₃ : C ⥤ ModuleCat.{0} R}
namespace GlobalTheory.CompanionTheory.RelKill
theorem _root_.solution (P : CH.Pairing F₁ F₂ F₃) (V : ObjectProperty C) {p n m : ℕ} (h : p + n = m)
    (b : CH.Cn F₁ p) (x : CH.Cn F₂ n) :
    (CH.Mor.restrict F₃ V.ι).pullC m (P.cupC h b x) =
      (pairU P V).cupC h ((CH.Mor.restrict F₁ V.ι).pullC p b) ((CH.Mor.restrict F₂ V.ι).pullC n x) := rfl
end GlobalTheory.CompanionTheory.RelKill
