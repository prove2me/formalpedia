-- Prove2me | Definitions.hex_bf.hex_e6.Def_ABCRadical
-- name    : ABCRadical
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T14:59:27.245545+00:00
-- url     : https://prove2.me/theorems/bfe62790-60bb-5c6e-aebd-a73f95f40706
-- title:
--   The radical of an integer and the quality of a triple (OpenAI's classical abc challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/ClassicalABC.lean` (openai/math, result family 383), copied unchanged except that `import Mathlib` is narrowed to the three Mathlib modules they use (each definition elaborates to the same term). The paper defines the radical on p. 1: “Write $\mathrm{rad}(m) = \prod_{p \mid m} p$ for the product of the distinct prime divisors of a positive integer $m$.” The paper's setting is “three coprime positive integers satisfying $a + b = c$” (p. 1). The paper has no name for the quotient $\log c/\log \mathrm{rad}(abc)$; the bundle calls it the quality of the triple. On p. 3 the paper writes: “A bound for the minimal discriminant by a fixed power of the conductor naturally suggests asking whether $\log c/\log \mathrm{rad}(abc)$ is bounded.” It continues: “The sharper conjecture asks whether its limit superior as $c$ tends to infinity is at most one.”
--
--   **Radical.** `OAI.NumberTheory.ABC.radical n` is the product, over the set of distinct prime factors of the natural number `n`, of those primes (Mathlib's `Nat.primeFactors`, with the product taken by `Finset.prod`). It is a natural number; for `n = 0` the set of prime factors is empty and the value is `1`.
--
--   **Quality.** `OAI.NumberTheory.ABC.quality a b c` is defined for all natural numbers $a, b, c$ and is the real number $\log c / \log \mathrm{rad}(abc)$, with `c` and the radical of the product `a * b * c` cast to the reals and `Real.log` the natural logarithm. Real division by $0$ gives $0$ in Lean, so the value is $0$ when the radical of $abc$ is $1$ (zero denominator) and also when $c = 1$ (zero numerator).
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf, p. 1, §1 (the radical rad(m), the quality of a triple); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ClassicalABC.lean (result family 383), Apache License 2.0

/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
module

public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# *abc* conjecture

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Abc_conjecture)
-/

@[expose] public section

namespace OAI.NumberTheory.ABC

/--
The radical of `n` is the product of the distinct prime factors of `n`.
-/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

/--
Quality `q(a, b, c)` of the triple `(a, b, c)` is defined as `q(a,b,c) = log (c) / log (rad(abc))`.
-/
noncomputable def quality (a b c : ℕ) : ℝ := (c : ℝ).log / (radical <| a * b * c : ℝ).log

end OAI.NumberTheory.ABC


