-- Prove2me | solution 2 for GlobalTheory.T.symmetricLevelChain_unfolded_position_exchange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:22:01.961043+00:00
-- url     : https://prove2.me/submissions/6a306dd3-4a97-4412-a3c9-ebe7fdff8c50

import Mathlib
import Definitions.hex_cc.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainUnfoldedPositionExchange
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_50.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricLevelChainUnfoldedPositionExchangeStatement
import Theorems.hex_e7.hex_41.Thm_GlobalTheory_SymChain_ExchangeProof_exchangeAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (ν : Measure k), IsUnitVol ν → ∀ (s κ : ℕ) (S : SymData k s κ) (t : Type) [Fintype t] [DecidableEq t], S.Pattern t → S.ExchangeAt t ν := by
  first | exact @GlobalTheory.SymChain.ExchangeProof.exchangeAt | exact GlobalTheory.SymChain.ExchangeProof.exchangeAt | (intros; apply GlobalTheory.SymChain.ExchangeProof.exchangeAt <;> assumption)
end _root_.GlobalTheory.T
