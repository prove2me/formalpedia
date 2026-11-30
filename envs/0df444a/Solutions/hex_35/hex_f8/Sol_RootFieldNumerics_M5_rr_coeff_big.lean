-- Prove2me | solution 1 for RootFieldNumerics.M5.rr_coeff_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:17:45.056122+00:00
-- url     : https://prove2.me/submissions/5d215ef8-b3fc-4526-b0ba-b013f157e876

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc
import Theorems.hex_c1.hex_5b.Thm_RootFieldNumerics_M5_rr_coeff_succ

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
theorem _root_.solution (w : ℕ → R) : ∀ m N n : ℕ, N ≤ n → (rr w m N).coeff n = 0
  | 0, N, n, h => by
    rw [rr]
    split_ifs with h0
    · simp
    · rw [coeff_one, if_neg (by omega)]
  | m + 1, 0, n, h => by simp [rr]
  | m + 1, N + 1, 0, h => absurd h (by omega)
  | m + 1, N + 1, n + 1, h => by
    rw [rr_coeff_succ, solution w m (N + 1) (n + 1) h, solution w m N n (by omega),
      solution w m N (n + 1) (by omega)]
    ring
end RootFieldNumerics.M5
