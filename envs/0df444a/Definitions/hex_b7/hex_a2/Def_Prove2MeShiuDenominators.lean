-- Prove2me | Definitions.hex_b7.hex_a2.Def_Prove2MeShiuDenominators
-- name    : Prove2MeShiuDenominators
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:24:36.073718+00:00
-- url     : https://prove2.me/theorems/b7a26d12-eac7-53c1-b9f9-23daf739f1b4
-- title:
--   Full harmonic denominators and their counting function
-- statement:
--   The reduced denominator of the nth harmonic number is full when it equals the least common multiple of the integers 1 through n. Count positive full indices up to a real bound. [Original question](https://arxiv.org/pdf/1607.02863#page=2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/3dea54fb7c73a22ef50892cfe9905f10eac717c4/results/shiu-harmonic-denominators/PROOF.md) · [Verification](https://github.com/1337isnot1337/solved-conjectures/blob/3dea54fb7c73a22ef50892cfe9905f10eac717c4/results/shiu-harmonic-denominators/REVIEW.md)
-- source:
--   Peter Shiu, The denominators of harmonic numbers, conjecture on p. 2, https://arxiv.org/pdf/1607.02863#page=2

import Mathlib

namespace Prove2MeShiuDenominators

def denominator (n : ℕ) : ℕ :=
  (∑ k ∈ Finset.Icc 1 n, (1 : ℚ) / (k : ℚ)).den

def commonMultiple (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

noncomputable def count (x : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊x⌋₊).filter fun n => denominator n = commonMultiple n).card

end Prove2MeShiuDenominators


