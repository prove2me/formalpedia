-- Prove2me | Definitions.hex_b2.hex_8a.Def_Prove2MeLargestTerminalAvoidance
-- name    : Prove2MeLargestTerminalAvoidance
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:23.733683+00:00
-- url     : https://prove2.me/theorems/b28a8773-83b7-5937-94eb-bba384ec5ede
-- title:
--   Bóna–Pantone exact asymptotic for largest-terminal avoidance — definitions
-- statement:
--   The forbidden patterns have increasing entries before the last slot, with every last-entry rank forbidden except the specified rank. Ranks run from one for the smallest to the pattern length for the largest. The limit compares the exact avoidance count with its leading term.
-- source:
--   Bóna and Pantone, Permutations avoiding sets of patterns with long monotone subsequences, Conjecture 6.4, https://arxiv.org/html/2103.06918v2#S6.SS4

import Mathlib

namespace Prove2MeLargestTerminalAvoidance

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

noncomputable def extendedScale (d n : ℕ) : ℝ :=
  let square := (d : ℝ)^2
  (increasingAvoidance n d : ℝ) * ((square+1)/square)^n *
    (square/(square+1))^((1-square)/2) * ((d : ℝ)/((d : ℝ)+1))^d

end Prove2MeLargestTerminalAvoidance


