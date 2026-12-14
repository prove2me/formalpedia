-- Prove2me | Definitions.hex_bf.hex_00.Def_PadicSchanuel
-- name    : PadicSchanuel
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T12:26:36.883311+00:00
-- url     : https://prove2.me/theorems/bf009580-a196-5d87-bbea-b62bb4407cbe
-- title:
--   The $p$-adic exponential disk, rational rank and exponential discrepancy (OpenAI's p-adic Schanuel challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/PadicSchanuel.lean` (openai/math, result family 382), copied unchanged except that `import Mathlib` is narrowed to the five Mathlib modules they use and the file is written in plain (non-`module`) form; each definition elaborates to the same term. The paper sets out its notation on p. 1: “Let $p$ be any prime and let $\mathbb{C}_p$ be the completion of an algebraic closure of $\mathbb{Q}_p$. Normalize the valuation by $v_p(p) = 1$. Write $D_p = \{z \in \mathbb{C}_p : v_p(z) > 1/(p-1)\}$, $E(z) = \exp_p(z) = \sum_{j \ge 0} z^j/j!$ $(z \in D_p)$. For a tuple $z = (z_1, \dots, z_n) \in D_p^n$ put $r(z) = \dim_{\mathbb{Q}} \langle z_1, \dots, z_n \rangle_{\mathbb{Q}}$ and $Ez = (E(z_1), \dots, E(z_n))$. Here $r(z)$ is the *rational rank* of the inputs.” And: “In fact, if $\mathrm{d}$ is the universal derivation of $\mathbb{C}_p$ over $\mathbb{Q}$, then $\omega(u) = \frac{\mathrm{d}E(u)}{E(u)} - \mathrm{d}u$ satisfies $\dim_{\mathbb{C}_p}\langle \omega(z_1), \dots, \omega(z_n) \rangle_{\mathbb{C}_p} = r(z)$.”
--
--   **`PadicComplex.expRadius p`.** The real number $p^{-1/(p-1)}$ (real power, real exponent). For a prime $p$ and $\mathbb{C}_p$ with the norm extending the $p$-adic norm ($\|p\| = p^{-1}$), the condition $\|z\| <$ `expRadius p` is the paper's $v_p(z) > 1/(p-1)$, the open disk $D_p$. The definition is made for every natural number $p$, with no primality hypothesis (it is $1$ at $p = 1$ and $0$ at $p = 0$); the statements assume `Fact p.Prime`.
--
--   **`rationalRank z`.** For a family $z$ of elements of a field $K$ of characteristic zero, the dimension over $\mathbb{Q}$ of the $\mathbb{Q}$-span of the set of values of $z$ (`Module.finrank ℚ (Submodule.span ℚ (Set.range z))`), as a natural number. It is the paper's $r(z)$; repeated entries count once, and an infinite-dimensional span would give the library's default $0$, which cannot occur for a finite tuple.
--
--   **`discrepancy z`.** For an element $z$ of a nontrivially normed field $K$ of characteristic zero, the element $(\exp z)^{-1} \cdot \mathrm{d}(\exp z) - \mathrm{d}z$ of the module $\Omega_{K/\mathbb{Q}}$ of Kähler differentials, where $\mathrm{d}$ is the universal derivation and $\exp$ is Mathlib's exponential of a normed algebra, the sum of the power series $\sum_k z^k/k!$ in the topology of $K$ (the library's default $0$ where it is not summable). This is the paper's $\omega(z)$, with the same sign. The paper's $E$ is defined on $D_p$ only; the two agree there, and the statements use `exp` only on points of $D_p$.
--
--   *Formalization note.* Two facts the paper takes for granted about its notation are not asserted by these definitions: that the series $\sum_j z^j/j!$ converges on $D_p$, and that $E(u) \ne 0$ there, so that $\omega(u)$ is defined. The Lean `exp` is a total function (the library's default $0$ where the series is not summable) and `discrepancy` uses the field inverse, with $0^{-1} = 0$. The paper writes on p. 1: “The exponential maps $D_p$ isometrically onto $1+D_p$, with inverse given by the logarithmic series.” The statements of this mission apply `exp` and `discrepancy` only at points of the disk.
-- source:
--   OpenAI, The p-adic Schanuel conjecture, OpenAI Math Release preprint, December 9, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/paper.pdf, p. 1, Introduction (the disk of convergence D_p, the rational rank r(z) and the forms ω(u)); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PadicSchanuel.lean (result family 382), Apache License 2.0

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # The p-adic Schanuel theorem -/

/-- The radius of convergence of the p-adic exponential. -/
noncomputable def PadicComplex.expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

namespace OAI.NumberTheory.Transcendence.PadicSchanuel

open PadicComplex NormedSpace KaehlerDifferential

/-- Rational rank of a finite tuple. -/
noncomputable def rationalRank {ι K : Type*} [Field K] [CharZero K] (z : ι → K) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range z))

/-- `ω(z)`, discrepancy of the universal derivation. -/
noncomputable def discrepancy {K : Type*} [NontriviallyNormedField K] [CharZero K]
    (z : K) : Ω[K⁄ℚ] :=
  (exp z)⁻¹ • D ℚ K (exp z) - D ℚ K z

end OAI.NumberTheory.Transcendence.PadicSchanuel


