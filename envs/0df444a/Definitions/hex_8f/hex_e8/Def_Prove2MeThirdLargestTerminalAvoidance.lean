-- Prove2me | Definitions.hex_8f.hex_e8.Def_Prove2MeThirdLargestTerminalAvoidance
-- name    : Prove2MeThirdLargestTerminalAvoidance
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:32.585152+00:00
-- url     : https://prove2.me/theorems/8fe890cc-e9f5-52f3-8a68-46d8eb44165d
-- title:
--   Bóna–Pantone exact asymptotic for third-largest-terminal avoidance — definitions
-- statement:
--   The forbidden patterns have increasing entries before the last slot, with every last-entry rank forbidden except the specified rank. Ranks run from one for the smallest to the pattern length for the largest. The limit compares the exact avoidance count with its leading term.
-- source:
--   Bóna and Pantone, Permutations avoiding sets of patterns with long monotone subsequences, Conjecture 6.2, https://arxiv.org/html/2103.06918v2#S6.SS2

import Mathlib

namespace Prove2MeThirdLargestTerminalAvoidance

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def Allowed {n : ℕ} (p : Perm n) (prefixLength lastRank : ℕ) : Prop :=
  ∀ pos : Fin (prefixLength+1) ↪o Fin n,
    StrictMono (fun i : Fin prefixLength => p (pos i.castSucc)) →
    (Finset.univ.filter (fun i : Fin (prefixLength+1) =>
      p (pos i) < p (pos (Fin.last prefixLength)))).card + 1 = lastRank

noncomputable def avoidanceCount (n prefixLength lastRank : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm n => Allowed p prefixLength lastRank)).card

noncomputable def scale (c b a : ℝ) (n : ℕ) : ℝ :=
  c*b^n*(n:ℝ)^(-a)

noncomputable def increasingAvoidance (n d : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun p : Perm n =>
    ¬ ∃ pos : Fin (d+1) ↪o Fin n, StrictMono (fun i => p (pos i)))).card

end Prove2MeThirdLargestTerminalAvoidance


