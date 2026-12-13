-- Prove2me | Definitions.hex_d9.hex_95.Def_VSubmissionVanDerWaerdenStatement
-- name    : VSubmissionVanDerWaerdenStatement
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T07:25:01.638125+00:00
-- url     : https://prove2.me/theorems/d995d6d8-0e4b-5fd0-9bc2-713a3fd44762
-- title:
--   Van der Waerden module Submission.VanDerWaerdenStatement
-- statement:
--   Module `Submission.VanDerWaerdenStatement` of the uniform van der Waerden lower-bound construction (anchored repeats; every real coefficient c<1/8 works with a threshold uniform in the number of colors). Definitions and proved lemmas from mvp593/math van-der-waerden, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math van-der-waerden/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames incl. GroupWithZero import, convert and gcongr fixes).

import Mathlib

namespace OAI

universe u

namespace QuantitativeVanDerWaerden

def MonoAP {α : Type u} (c : ℕ → α) (k a d : ℕ) : Prop :=
  ∀ j < k, c (a + j * d) = c a

def HasMonoAP {α : Type u} (c : ℕ → α) (k N : ℕ) : Prop :=
  ∃ a d, 0 < d ∧ a + (k - 1) * d < N ∧ MonoAP c k a d

def IsRamsey (α : Type u) (k N : ℕ) : Prop :=
  ∀ c : ℕ → α, HasMonoAP c k N

/-- The least positive Ramsey interval size. Statements about its Ramsey
property require a finiteness proof; no such proof is built into this definition. -/
noncomputable def W (r k : ℕ) : ℕ :=
  sInf {N : ℕ | 0 < N ∧ IsRamsey (Fin r) k N}

open Filter

end QuantitativeVanDerWaerden

end OAI

/-!
Released under Apache 2.0 as described in LICENSE.

Parameterized target for the Big O Speedrun van der Waerden board,
https://bigospeedrun.com/other/van-der-waerden.

The definitions above are the definitions of OpenAI's `QuantitativeVanDerWaerden.lean`
(openai/math at 1581d4cb), unchanged, without its one theorem (which carries the
coefficient 1/100000 and a placeholder proof). This file adds one definition and
assumes no estimate or proof of any bound.
-/

namespace BigOSpeedrun.VanDerWaerden

open OAI.QuantitativeVanDerWaerden

/-- The board's claim: `W_r(k) > k^(c k floor(log2 r))` for all large `k`, with one
threshold `K` for every number of colors `r >= 2`.

`Nat.log 2 r` is `floor (log2 r)`. The controller substitutes an exact positive
rational for `c`. Larger values are better. A claim at `c` also gives every smaller
coefficient. A proof of `Bound c` forces `W r k` to be finite for every `k >= max K 1`
and `r >= 2`: the left side is at least `1`, and `W r k = 0` (the value of `sInf` on the
empty set) would make the inequality false. -/
def Bound (c : ℚ) : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
    (k : ℝ) ^ ((c : ℝ) * k * (Nat.log 2 r : ℝ)) < (W r k : ℝ)

end BigOSpeedrun.VanDerWaerden


