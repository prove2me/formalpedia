-- Prove2me | Definitions.hex_65.hex_e3.Def_ExtendedRiemannHypothesis
-- name    : ExtendedRiemannHypothesis
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T21:58:05.895143+00:00
-- url     : https://prove2.me/theorems/65e342b5-f117-55af-b21f-43007c82d1e3
-- title:
--   Dedekind zeta continuations and the extended Riemann hypothesis for a number field (OpenAI's ERH challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean` (openai/math, result family 384), copied unchanged except that `import Mathlib` is narrowed to the Mathlib modules they use (each definition elaborates to the same term). The paper sets out the Dedekind zeta function on p. 1: “Write $\mathcal{O}_K$ for the ring of integers of $K$ and $N\mathfrak{a} = |\mathcal{O}_K/\mathfrak{a}|$ for the norm of a nonzero integral ideal $\mathfrak{a}$. The Dedekind zeta function of $K$ [Ded, Supplement XI] is given by $\zeta_K(s) = \sum_{\mathfrak{a} \ne 0} (N\mathfrak{a})^{-s} = \prod_{\mathfrak{p}} (1 - (N\mathfrak{p})^{-s})^{-1}$ ($\Re s > 1$), where the sum runs over nonzero integral ideals and the product over nonzero prime ideals. Hecke [Hec] proved that $\zeta_K$ extends meromorphically to the plane with just one pole, a simple pole at $s = 1$.” The paper states the extended Riemann hypothesis as “**Theorem 1.1** (Extended Riemann hypothesis). *For every number field $K$, every zero of $\zeta_K(s)$ in the strip $0 < \Re s < 1$ lies on the line $\Re s = 1/2$.*” and adds: “For $K = \mathbb{Q}$, the Dedekind zeta function is the Riemann zeta function $\zeta(s)$.” The bundle has no separate definition for the Riemann zeta function: the case $K = \mathbb{Q}$ is the one instance of `NumberField.dedekindZeta` and `IsDedekindZeta`, and the Riemann hypothesis is a separate milestone in terms of Mathlib's `riemannZeta`.
--
--   **`IsDedekindZeta K Z`.** For a number field `K` and a function `Z : ℂ → ℂ`, this says that `Z` is differentiable on $\mathbb{C} \setminus \{1\}$ and that `Z s = NumberField.dedekindZeta K s` for every `s` with $\Re s > 1$. Mathlib's `NumberField.dedekindZeta` is the series of the paper's display; it is not the continuation. A `Z` with this property is determined on $\mathbb{C} \setminus \{1\}$ by its values on $\Re s > 1$.
--
--   **`ExtendedRiemannHypothesis K`.** For every `Z` with `IsDedekindZeta K Z` and every `s` with $0 < \Re s < 1$ and `Z s = 0`, we have $\Re s = 1/2$. The definition does not require that a `Z` exist; the paper cites Hecke for its existence.
--
--   **`GRH.trivialZeros χ`.** For a Dirichlet character `χ` modulo `q`, a set of integers: $\{-2(n+1) : n \in \mathbb{N}\}$ if $q = 1$; otherwise $\{-2n - 1 : n \in \mathbb{N}\}$ if `χ` is odd and $\{-2n : n \in \mathbb{N}\}$ if `χ` is even. The paper does not define it; it serves the statement of the generalized Riemann hypothesis, which the paper does not state separately.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf, p. 1, §1 (the Dedekind zeta function and the strip), Theorem 1.1; Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/ExtendedRiemannHypothesis.lean (result family 384), Apache License 2.0

/-
Copyright 2026 The Formal Conjectures Authors.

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

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-!
# Riemann Hypothesis and its generalizations

The Riemann Hypothesis asserts that all non-trivial zeros of the Riemann zeta function
$\zeta(s)$ have real part $\frac{1}{2}$. The trivial zeros are the negative even integers
$-2, -4, -6, \ldots$. The hypothesis is one of the seven Millennium Prize Problems
posed by the Clay Mathematics Institute.

The Generalized Riemann Hypothesis extends this to Dirichlet $L$-functions of primitive
Dirichlet characters. The Extended Riemann Hypothesis extends it to Dedekind zeta functions of
number fields.

*References:*
- [The Clay Institute](https://www.claymath.org/wp-content/uploads/2022/05/riemann.pdf)
- [Wikipedia: Riemann hypothesis](https://en.wikipedia.org/wiki/Riemann_hypothesis)
- [Wikipedia: Generalized Riemann hypothesis](https://en.wikipedia.org/wiki/Generalized_Riemann_hypothesis)
- [Wikipedia: Dedekind zeta function](https://en.wikipedia.org/wiki/Dedekind_zeta_function)
- J. Neukirch, *Algebraic Number Theory*, Springer (Grundlehren 322), 1999, Chapter VII, §5.
- D. A. Marcus, *Number Fields*, Springer (GTM 81), 1977, Chapter VII.
-/

@[expose] public section

namespace OAI.NumberTheory

namespace GRH

open scoped Classical

/-- Let $\chi$ be a Dirichlet character, `trivialZeros` is the set of trivial zeros of the
Dirichlet $L$-function of $\chi$ which is always a set of non-positive integers.
- $\chi = 1$ then the Dirichlet $L$-function is the Riemann zeta function, having trivial
  zeroes at all negative even integers (exclude $0$).
- $\chi$ is odd, then the trivial zeroes are the negative odd integers.
- $\chi \neq 1$ is even, then the trivial zeroes are the non-positive even integers. -/
def trivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ) } else
    if χ.Odd then { -2 * n - 1 | (n : ℕ) } else
      { - 2 * n | (n : ℕ) }

end GRH

namespace ERH

/-- `Z` is a Dedekind zeta function of the number field `K`: it is holomorphic away from $s = 1$
and agrees with the Dedekind zeta series of `K` on $\operatorname{Re} s > 1$, where that series
converges. Such a `Z` is uniquely determined on $\mathbb{C} \setminus \{1\}$.

Mathlib's `NumberField.dedekindZeta` is only the Dirichlet series. Outside
$\operatorname{Re} s > 1$ it takes the junk value $0$, so we quantify over continuations
instead. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- The **Extended Riemann Hypothesis** for a number field $K$: every zero of (the analytic
continuation of) the Dedekind zeta function $\zeta_K$ in the critical strip
$0 < \operatorname{Re} s < 1$ has real part $\frac{1}{2}$. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

end ERH

end OAI.NumberTheory


