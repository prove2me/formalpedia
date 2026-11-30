-- Prove2me | solution 1 for GlobalTheory.FiniteOrderUnipotent.comm_geom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:36:26.782689+00:00
-- url     : https://prove2.me/submissions/f6697774-9ae5-45e2-b0c6-30a839e2c9ee

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]
namespace GlobalTheory.FiniteOrderUnipotent
theorem _root_.solution (B : AddMonoid.End A) (n : ℕ) : Commute (B - 1) (∑ i ∈ range n, B ^ i) :=
  Commute.sum_right _ _ _ fun i _ => ((Commute.refl B).pow_right i).sub_left (Commute.one_left _)
end GlobalTheory.FiniteOrderUnipotent
