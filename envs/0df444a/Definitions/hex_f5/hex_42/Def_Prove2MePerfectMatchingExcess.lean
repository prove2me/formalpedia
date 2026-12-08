-- Prove2me | Definitions.hex_f5.hex_42.Def_Prove2MePerfectMatchingExcess
-- name    : Prove2MePerfectMatchingExcess
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:14:58.923566+00:00
-- url     : https://prove2.me/theorems/f542d25d-6c2e-55fc-8778-9c74eb9c2fd9
-- title:
--   Hartke–Stolee–West–Yancey divergence of the perfect-matching excess tail — definitions
-- statement:
--   The extremal count is for actual simple graphs of even order 2n. Perfect matchings are spanning matching subgraphs. The tail minimum considers every later matching count, not only those on a subsequence.
-- source:
--   Hartke, Stolee, West and Yancey, Extremal Graphs with a Given Number of Perfect Matchings, Conjecture 9.15, https://dwest.web.illinois.edu/pubs/perfmat.pdf#page=21

import Mathlib

namespace Prove2MePerfectMatchingExcess

noncomputable def perfectCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {M : G.Subgraph // M.IsPerfectMatching}

noncomputable def extremalEdges (n p : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ G : SimpleGraph (Fin (2*n)), perfectCount G = p ∧ G.edgeSet.ncard = m}

noncomputable def lowerBound (p : ℕ) : ℝ :=
  (Real.sqrt (8 * ((1+Nat.log 2 (p-1) : ℕ) : ℝ)+1) - 3) / 4

noncomputable def tailMin (c : ℕ → ℤ) (p : ℕ) : ℤ :=
  sInf (c '' {q : ℕ | p ≤ q})

end Prove2MePerfectMatchingExcess


