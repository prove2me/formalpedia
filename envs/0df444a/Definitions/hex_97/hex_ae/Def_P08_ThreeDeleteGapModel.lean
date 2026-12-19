-- Prove2me | Definitions.hex_97.hex_ae.Def_P08_ThreeDeleteGapModel
-- name    : P08_ThreeDeleteGapModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T20:56:43.69871+00:00
-- url     : https://prove2.me/theorems/97ae848c-91b0-5396-908b-b2009bff85a2
-- title:
--   Natural-number constraints for a three-deletion gap
-- statement:
--   States the natural-number hypotheses for the forced-gap and forbidden-interval arithmetic consequences.
-- source:
--   GitLab research/p13-prove2me-parallel-b, commit 0b89efea4eb1552aa0600049f79c6abf1976e4a9, .github/research/formalization/P13/B/workbench/P08-three-delete-source-gap-213800/Proof.lean; fixed original event 2512323e697a949849c847245688102472bf139f.

import Std

namespace P08Triple

def Statement : Prop :=
  ∀ (r h b c dist : Nat),
    h ≤ r - 1 → b ≤ r - 1 → b + c ≤ r → 2*r - 1 ≤ h + b + c →
    (b + r ≤ r ∨ 2*r - 1 ≤ b + r) → 0 < b →
    h = r - 1 ∧ b = r - 1 ∧ c = 1 ∧ h + b = 2*r - 2 ∧
    (4 ≤ r → dist + h + b + (r + 2) = 4*r + 1 → r < dist ∧ dist < 2*r - 1)

end P08Triple


