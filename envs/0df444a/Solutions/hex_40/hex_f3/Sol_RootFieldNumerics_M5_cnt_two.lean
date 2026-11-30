-- Prove2me | solution 1 for RootFieldNumerics.M5.cnt_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:27:08.368931+00:00
-- url     : https://prove2.me/submissions/bbdce4cd-de7c-4276-84db-6db7c103c6b4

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
namespace RootFieldNumerics.M5
theorem _root_.solution (n d e : ℕ) (he : e ≤ d) :
    cnt n d (n + e + 1) + cnt n d (n + e) = (n + d).choose n * d.choose e := by
  unfold cnt
  rw [if_pos (by omega : n < n + e + 1), show n + e + 1 - 1 - n = e by omega]
  rcases e with _ | e
  · rw [if_neg (by omega : ¬ n < n + 0)]
    split_ifs with h
    · simp [h]
    · simp
  · obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [if_pos (by omega : n < n + (e + 1)), show n + (e + 1) - 1 - n = e by omega,
      if_neg (by omega : ¬ d + 1 = 0), if_neg (by omega : ¬ d + 1 = 0), Nat.add_sub_cancel, Nat.choose_succ_succ' d e]
    ring
end RootFieldNumerics.M5
