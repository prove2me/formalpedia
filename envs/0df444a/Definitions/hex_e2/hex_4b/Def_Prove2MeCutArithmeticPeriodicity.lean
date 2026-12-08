-- Prove2me | Definitions.hex_e2.hex_4b.Def_Prove2MeCutArithmeticPeriodicity
-- name    : Prove2MeCutArithmeticPeriodicity
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:18:30.028418+00:00
-- url     : https://prove2.me/theorems/e24b9a7b-e4e8-5316-b0cc-f58129879687
-- title:
--   Exact arithmetic tails for the two CUT games with preperiod — definitions
-- statement:
--   A legal cut of size d>0 replaces n by d+1 positive piles with total n. The option value is the bitwise XOR of their single-pile values. A Sprague–Grundy function has value zero at zero and the least excluded option value at every positive pile size. The explicit sequence starts with a six-term positive prefix and then repeats twelve residue classes with additive increment eight.
-- source:
--   Dailly–Duchêne–Larsson–Paris, §3.3 and Open Problem 4, https://arxiv.org/abs/1803.02621

import Mathlib

namespace Prove2MeCutArithmeticPeriodicity

def Split (C : Set ℕ) (n : ℕ) (parts : List ℕ) : Prop :=
  ∃ d ∈ C, 0 < d ∧ parts.length=d+1 ∧ (∀ p ∈ parts, 0 < p) ∧ parts.sum=n

def Option (C : Set ℕ) (f : ℕ → ℕ) (n g : ℕ) : Prop :=
  ∃ parts, Split C n parts ∧ (parts.map f).foldr Nat.xor 0=g

def SpragueGrundy (C : Set ℕ) (f : ℕ → ℕ) : Prop :=
  f 0=0 ∧ ∀ n : ℕ, 0 < n → ¬ Option C f n (f n) ∧ ∀ g < f n, Option C f n g

def sequence (n : ℕ) : ℕ :=
  if n < 7 then [0,0,1,2,3,1,4][n]!
  else 8*((n-7)/12)+[3,2,4,5,6,7,8,9,7,11,9,8][(n-7)%12]!

def ArithmeticFrom (f : ℕ → ℕ) (start p s : ℕ) : Prop :=
  ∀ n : ℕ, start ≤ n → f (n+p)=f n+s

end Prove2MeCutArithmeticPeriodicity


