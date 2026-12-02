-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.firstHit_eq_of_hit_of_minimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:26:34.545519+00:00
-- url     : https://prove2.me/submissions/d61166d9-d487-4065-b797-0c4bd597d1c4

import Definitions.hex_27.hex_19.Def_SquareMaximality_ClosedWalk_Reflection
import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
import Theorems.hex_16.hex_f6.Thm_SquareMaximality_ClosedWalk_onePosition_firstHit
import Theorems.hex_f2.hex_cb.Thm_SquareMaximality_ClosedWalk_firstHit_minimal

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution {n σ : ℕ} (γ : OneWord n) (k : ℤ)
    (hk : k ∈ oneVisited γ) (hσ : σ ≤ n) (hhit : onePosition γ σ = k)
    (hmin : ∀ t < σ, onePosition γ t ≠ k) : firstHit γ k hk = σ := by
  apply Nat.le_antisymm
  · exact firstHit_minimal γ k hk hσ hhit
  · by_contra hnot
    have hlt : firstHit γ k hk < σ := by omega
    exact hmin _ hlt (onePosition_firstHit γ k hk)
end SquareMaximality.ClosedWalk
