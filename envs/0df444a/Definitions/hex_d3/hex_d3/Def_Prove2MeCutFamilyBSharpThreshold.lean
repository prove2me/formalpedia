-- Prove2me | Definitions.hex_d3.hex_d3.Def_Prove2MeCutFamilyBSharpThreshold
-- name    : Prove2MeCutFamilyBSharpThreshold
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:18:43.313551+00:00
-- url     : https://prove2.me/theorems/d3d373f9-1d01-5751-ba52-532b1e28bfc1
-- title:
--   Sharp threshold in Ellis–Thanatipanonda CUT Family B — definitions
-- statement:
--   A legal cut of size d>0 replaces n by d+1 positive piles with total n. The option value is the bitwise XOR of their single-pile values. A Sprague–Grundy function has value zero at zero and the least excluded option value at every positive pile size. Neither even nor odd cut set is assumed finite.
-- source:
--   Ellis–Thanatipanonda, §7 Conjecture 2, sharp converse and formalization, https://arxiv.org/abs/2203.02457

import Mathlib

namespace Prove2MeCutFamilyBSharpThreshold

def Split (C : Set ℕ) (n : ℕ) (parts : List ℕ) : Prop :=
  ∃ d ∈ C, 0 < d ∧ parts.length=d+1 ∧ (∀ p ∈ parts, 0 < p) ∧ parts.sum=n

def Option (C : Set ℕ) (f : ℕ → ℕ) (n g : ℕ) : Prop :=
  ∃ parts, Split C n parts ∧ (parts.map f).foldr Nat.xor 0=g

def SpragueGrundy (C : Set ℕ) (f : ℕ → ℕ) : Prop :=
  f 0=0 ∧ ∀ n : ℕ, 0 < n → ¬ Option C f n (f n) ∧ ∀ g < f n, Option C f n g

end Prove2MeCutFamilyBSharpThreshold


