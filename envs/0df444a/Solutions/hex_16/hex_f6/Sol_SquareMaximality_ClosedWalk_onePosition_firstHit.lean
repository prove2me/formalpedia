-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.onePosition_firstHit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:25:36.638863+00:00
-- url     : https://prove2.me/submissions/67fd076a-2743-45b4-b47f-0e588329ab86

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
import Theorems.hex_71.hex_98.Thm_SquareMaximality_ClosedWalk_firstHit_mem

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n : ℕ} (γ : OneWord n) (k : ℤ)
    (hk : k ∈ oneVisited γ) : onePosition γ (firstHit γ k hk) = k :=
  (mem_hitTimes.mp (firstHit_mem γ k hk)).2
end SquareMaximality.ClosedWalk
