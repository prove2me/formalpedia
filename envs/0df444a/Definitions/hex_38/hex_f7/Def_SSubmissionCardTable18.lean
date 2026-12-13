-- Prove2me | Definitions.hex_38.hex_f7.Def_SSubmissionCardTable18
-- name    : SSubmissionCardTable18
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T12:56:57.060017+00:00
-- url     : https://prove2.me/theorems/38f767ac-556c-55da-b549-f8a6327054dd
-- title:
--   S module Submission.CardTable18
-- statement:
--   Modules of the 18-move Maker-Breaker Snaky strategy on Z^2: the 1,973-card certificate (Gen17s18 chunks), card soundness, plane policy, and the Bound 18 bookkeeping. mvp593/math snaky, crediting Nandor Sieben (strategy), gotrevor (cards) and MultiAgency.
-- source:
--   mvp593/math snaky (benchmark-18 branch bundle; Sieben strategy, gotrevor cards, MultiAgency policy; Apache-2.0). Retargeted to Lean v4.33.1/Mathlib 0df444a (already pinned; only de-privatization of cross-module private lemmas).

import Definitions.hex_37.hex_f7.Def_SSubmissionGen17s18AllA
import Definitions.hex_5a.hex_f6.Def_SSubmissionGen17s18AllB

namespace Snaky.CardTable18

def tree : CTree := Gen17s18.tree

def getK : Nat → Option Card := tree.get

theorem tree_ok : tree.all (cardOK getK) = true := Gen17s18.tree_ok

theorem root_ok : rootOK getK 17 17 1972 ⟨1, 0, 0, 1, 0, 0⟩ = true := by
  decide +kernel

theorem root_height : (getK 1972).all (fun c => decide (c.h ≤ 18)) = true := by
  decide +kernel

end Snaky.CardTable18


