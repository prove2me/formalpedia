-- Prove2me | Definitions.hex_12.hex_18.Def_Vosper
-- name    : Vosper
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T08:10:15.980837+00:00
-- url     : https://prove2.me/theorems/12188f13-e73e-5ff4-bcde-1189c4645ef4
-- title:
--   Arithmetic progressions in ZMod p
-- statement:
--   `Vosper.progression a d n` is the set $\{a + i d : 0 \le i < n\}$ of the first $n$ terms of the arithmetic progression in $\mathbb{Z}/p\mathbb{Z}$ with start $a$ and common difference $d$.
--
--   Source: A. G. Vosper, *The critical pairs of subsets of a group of prime order*, J. London Math. Soc. 31 (1956). An independent, machine-verified proof by Rasmus Østergaard, with assistance from ChatGPT, written by minimal fragments (Hamidoune's method) directly on Mathlib's Cauchy–Davenport. Another proof of the same theorem is on Prove2Me as `AbelianPromises.Dichotomy.vosper`.
-- source:
--   A. G. Vosper, The critical pairs of subsets of a group of prime order, J. London Math. Soc. 31 (1956), 200-205

import Mathlib.Combinatorics.Additive.CauchyDavenport

namespace Vosper

/-- The first n terms starting at a with common difference d. -/
def progression {p : ℕ} (a d : ZMod p) (n : ℕ) : Finset (ZMod p) :=
  (Finset.range n).image fun i => a + i • d

end Vosper


