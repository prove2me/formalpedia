-- Prove2me | Definitions.hex_a9.hex_ab.Def_VHC_YoungScoreComparison
-- name    : VHC_YoungScoreComparison
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-03T17:26:53.777825+00:00
-- url     : https://prove2.me/theorems/a9ab88ac-13c7-5232-b368-545c2794f346
-- title:
--   Score comparison for the graph-election construction
-- statement:
--   The preferred candidate attains a Young score of at least two and at least the Young score of the designated rival 1.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, Theorems 9 and 10, https://arxiv.org/abs/1811.05438. This implementation adds explicit ballot-balance and neighbor-test candidates, private singleton tests, and cyclic padding.

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection

namespace VHC.YoungControl

/-- The two score inequalities used to read the graph answer from the constructed election. -/
def scoreTest (C : Finset ℕ) (B : List (List ℕ)) (p : ℕ) : Prop :=
  ∃ sp sq : ℕ, IsYoungScore C B p sp ∧ IsYoungScore C B 1 sq ∧ 2 ≤ sp ∧ sq ≤ sp

end VHC.YoungControl


