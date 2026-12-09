-- Prove2me | Definitions.hex_f5.hex_73.Def_MindUpload_OneLostAudit_admissible
-- name    : MindUpload_OneLostAudit_admissible
-- status  : Definition
-- author  : @Secousses
-- created : 2026-12-09T07:25:25.559401+00:00
-- url     : https://prove2.me/theorems/f573f5c5-862a-5ab7-87dd-3b25eff78823
-- title:
--   Admissible gap lists for the one-lost-audit capacity
-- statement:
--   An admissible gap list records the lengths of consecutive inspection gaps along a one-dimensional audit line with cap $C \ge 2$. The empty list is admissible. A single gap is admissible when its length is at least $1$ and strictly less than $C$. A longer list is admissible when its first gap has length at least $1$ and strictly less than $C$, the sum of its first two gaps is at most $C$, and the tail starting at the second gap is itself admissible.
--
--   The predicate therefore encodes designs that stay valid if any one interior report is lost, so that two neighbouring gaps merge into one. It is the design predicate used by the exact capacity theorem for the one-lost-audit problem, which characterises the achievable spans for a given number of gaps and cap.
--
--   **Formalization Note** In Lean, $admissible$ is defined by pattern matching on lists: the empty case is trivially true, the singleton case bounds the sole gap, and the cons case bounds the head gap, bounds the merged pair, and recurses on the tail from the second gap.
-- source:
--   Prove2Me theorem MindUpload.OneLostAudit.oneLostAuditCapacity (75f5b7d1-3084-5891-a708-304079ffc593), preamble definitions; origin https://mind-upload.com/future.html

import Mathlib.Data.Nat.Init
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

namespace MindUpload.OneLostAudit

def admissible (cap : ℕ) : List ℕ → Prop
  | [] => True
  | [a] => 1 ≤ a ∧ a < cap
  | a :: b :: gs => 1 ≤ a ∧ a < cap ∧ a + b ≤ cap ∧ admissible cap (b :: gs)

end MindUpload.OneLostAudit


