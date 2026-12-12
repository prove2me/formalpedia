-- Prove2me | Definitions.hex_bb.hex_5b.Def_LL_AkenoExc1213_excCount
-- name    : LL_AkenoExc1213_excCount
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-12T20:59:22.35887+00:00
-- url     : https://prove2.me/theorems/bb5b4ab4-77e5-5e42-bf73-23a9b58c9c26
-- title:
--   Exceptions in the window $(X/2,X]$
-- statement:
--   For predicates $S,P$ on the naturals and real $X$, the number of integers $N$ with $1\le N\le\lfloor X\rfloor$, $X/2<N$, $S(N)$ true and $P(N)$ false.

import Mathlib

namespace LL_AkenoExc1213

noncomputable section

open Real Finset
open scoped ContDiff ArithmeticFunction.vonMangoldt
open scoped Classical

noncomputable def excCount (S P : ℕ → Prop) (X : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊X⌋₊).filter (fun N : ℕ => X / 2 < (N : ℝ) ∧ S N ∧ ¬ P N)).card

end

end LL_AkenoExc1213


