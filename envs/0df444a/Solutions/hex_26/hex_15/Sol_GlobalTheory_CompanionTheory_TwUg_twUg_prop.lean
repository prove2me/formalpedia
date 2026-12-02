-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwUg.twUg_prop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:13:41.955192+00:00
-- url     : https://prove2.me/submissions/9708ecfd-5fb4-43b1-b5d1-2f457f6a8e11

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_31.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwUgCompAlgebraMap
import Theorems.hex_ff.hex_28.Thm_GlobalTheory_CompanionTheory_TwUg_twUg_map
import Theorems.hex_a8.hex_8c.Thm_GlobalTheory_CompanionTheory_TwUg_twUg_kb
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_CompanionTheory_TwUg_geomPt_galMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
namespace GlobalTheory.CompanionTheory.TwUg
theorem _root_.solution : CrystallineSemistableComparison.E.TwUg := fun _ _ _ σ =>
  ⟨fun _ _ f => GlobalTheory.CompanionTheory.TwUg.twUg_map σ f, fun A x => GlobalTheory.CompanionTheory.TwUg.twUg_kb σ A x,
    fun M A y => GlobalTheory.CompanionTheory.TwUg.geomPt_galMap M σ A y⟩
end GlobalTheory.CompanionTheory.TwUg
