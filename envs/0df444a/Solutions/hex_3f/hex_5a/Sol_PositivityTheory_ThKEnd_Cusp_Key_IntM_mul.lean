-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.Key.IntM.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:23:55.347483+00:00
-- url     : https://prove2.me/submissions/37754263-fb6b-4d3e-9bcf-c28702d3c3b2

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_e0.hex_55.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ExistsCond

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
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.Key
open scoped Matrix
open Filter Topology ValuativeRel GlobalTheory.SplitFlip GlobalTheory.SplitWeil
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
namespace PositivityTheory.ThKEnd.Cusp.Key
namespace IntM
theorem _root_.solution {a b c : Type} [Fintype b] {Y : Matrix a b k} {Z : Matrix b c k} (h : IntM Y) (h' : IntM Z) : IntM (Y * Z) :=
  fun i j => show (Y * Z) i j ∈ (valuation k).integer from
    Subring.sum_mem _ fun l _ => Subring.mul_mem _ (h i l) (h' l j)
end IntM
end PositivityTheory.ThKEnd.Cusp.Key
