-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeKillC.cone_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:24:15.58035+00:00
-- url     : https://prove2.me/submissions/eb70a9c4-db5b-479b-8d3b-38e1f69050af

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemBOfSub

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
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeKillC
universe w
variable {R : Type} [CommRing R]
variable {K L : Cx.{w} R}
namespace GlobalTheory.CompanionTheory.ConeKillC
theorem _root_.solution (t : AD K L) (n : ℕ) (b : L.X n) (x : K.X n) :
    (cone t).d n ((b, x) : L.X n × K.X n) = ((L.d n b + t.r n x, K.d n x) : L.X (n + 1) × K.X (n + 1)) := rfl
end GlobalTheory.CompanionTheory.ConeKillC
