-- Prove2me | solution 1 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:14:55.778562+00:00
-- url     : https://prove2.me/submissions/2a87cef8-9784-488b-bcf3-010a25abbfac

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
namespace PositivityTheory.ThKG.LocalRamifiedLeviRestriction
theorem _root_.solution {a b : k} {A : Matrix m n k} {B : Matrix n p k} (hA : A ∈ mb m n a) (hB : B ∈ mb n p b) : A * B ∈ mb m p (a * b) :=
  fun i j => by
    rw [Matrix.mul_apply]
    refine (valuation k).map_sum_le fun l _ => ?_
    rw [map_mul, map_mul]
    exact mul_le_mul' (hA i l) (hB l j)
end PositivityTheory.ThKG.LocalRamifiedLeviRestriction
