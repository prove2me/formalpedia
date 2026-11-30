-- Prove2me | solution 1 for GlobalTheory.GenericCharBlock.diagUnit_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:58:57.13791+00:00
-- url     : https://prove2.me/submissions/7db321f1-e7fc-4b6f-86a9-7b0e3a9e958d

import Mathlib
import Definitions.hex_b4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockUpperOfGenericCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.GenericCharBlock
open Matrix
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.GenericCharBlock
theorem _root_.solution (f : ι → K) (hf : ∀ a, f a ≠ 0) : (diagUnit f hf).val = diagonal f := rfl
end GlobalTheory.GenericCharBlock
