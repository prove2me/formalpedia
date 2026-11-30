-- Prove2me | solution 1 for RootFieldNumerics.M5.rr_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:35:24.188131+00:00
-- url     : https://prove2.me/submissions/a946c4f1-eab0-4ae7-bc22-f4e684aa42a0

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open RootFieldNumerics RootFieldNumerics.M5
variable {R : Type} [CommRing R]
namespace RootFieldNumerics.M5
theorem _root_.solution (w : ℕ → R) : ∀ m N : ℕ, m < N → rr w m N = X ^ m
  | 0, N, h => by simp [rr, h.ne']
  | m + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, N + 1, h => by
    rw [rr, solution w m (N + 1) (by omega), solution w m N (by omega)]
    ring
end RootFieldNumerics.M5
