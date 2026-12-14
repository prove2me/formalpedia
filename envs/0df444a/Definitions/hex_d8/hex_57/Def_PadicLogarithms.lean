-- Prove2me | Definitions.hex_d8.hex_57.Def_PadicLogarithms
-- name    : PadicLogarithms
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T17:37:57.884+00:00
-- url     : https://prove2.me/theorems/d8579c5b-de93-56bd-b82d-5d96268d7289
-- title:
--   The normalized p-adic logarithm, the algebraic numbers in C_p, the radius of the p-adic exponential and the primes above p (OpenAI's Leopoldt / Gross–Kuz'min challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/PadicLogarithms.lean` (openai/math, result family 382), copied unchanged except that `import Mathlib` is narrowed to the three Mathlib modules they use and the challenge's `module` format is made plain (each definition elaborates to the same term; only the module system's `@[expose]` attribute is absent). The paper fixes its setting on p. 1: “Fix a prime $p$. Write $\mathbf{C}_p$ for the completed algebraic closure of $\mathbf{Q}_p$ and fix an embedding $\iota_p : \overline{\mathbf{Q}} \hookrightarrow \mathbf{C}_p$. We use the homomorphism $\log_p : \mathbf{C}_p^\times \to \mathbf{C}_p$ given near $1$ by the logarithmic series and normalized by $\log_p p = 0$.”
--
--   **`PadicComplex.IsLog p f`.** A function $f : K \to K$ on a normed field $K$ satisfies `IsLog p` if $f(0) = 0$; $f(xy) = f(x) + f(y)$ for nonzero $x, y$; $f(p) = 0$; and for every $x$ with $\|x\| < 1$ the series $\sum_{n \ge 0} (-1)^n x^{n+1}/(n+1)$ converges to $f(1+x)$. This is the paper's “homomorphism … given near $1$ by the logarithmic series and normalized by $\log_p p = 0$”, with the value $0$ at $0$ added so that it is a function on all of $K$.
--
--   **`PadicComplex.log`.** On $\mathbb{C}_p$ (Mathlib's `ℂ_[p]`, the completed algebraic closure of $\mathbb{Q}_p$), `log` is `Classical.epsilon (IsLog p)`: a function satisfying `IsLog p`, chosen by the axiom of choice (and arbitrary if none exists). The bundle proves neither that such a function exists nor that it is unique; the paper's $\log_p$ is one.
--
--   **`PadicComplex.expRadius p`.** The real number $p^{-1/(p-1)}$. The paper's condition on p. 4, “$|x_i y_j|_p < p^{-1/(p-1)}$ for all $i, j$, where $|p|_p = p^{-1}$”, is the condition that a product has norm below it, for the norm of `ℂ_[p]` with $\|p\| = p^{-1}$. The paper calls the open disc of this radius “the disc of convergence” of $\exp_p$ (abstract).
--
--   **`cpAlg p`.** The intermediate field `algebraicClosure ℚ ℂ_[p]` of `ℂ_[p]`: the elements algebraic over $\mathbb{Q}$. It is the image $\iota_p(\overline{\mathbf{Q}})$ of the paper, and does not depend on the embedding $\iota_p$.
--
--   **`PrimeAbove F p`.** For a number field $F$ and a natural number $p$, the nonzero prime ideals $v$ of the ring of integers `𝓞 F` (elements of `IsDedekindDomain.HeightOneSpectrum (𝓞 F)`) that contain $p$. For a prime $p$ these are the finite places above $p$; the paper writes (p. 3) “Write $S_p(F)$ for the set of places of $F$ above $p$.”
--
--   The bundle also sets, as the challenge does, `attribute [local instance 2000] Valued.completable`; being local, this attribute is repeated in each statement that needs it.
-- source:
--   OpenAI, The conjectures of Leopoldt and Gross–Kuz’min, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf, p. 1, Introduction (the normalized p-adic logarithm, the algebraic numbers in Cp, the places above p); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/PadicLogarithms.lean (result family 382), Apache License 2.0

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

noncomputable section

namespace PadicComplex

/-- The normalized p-adic logarithm takes products of nonzero elements to sums,
agrees with the usual series near 1, and vanishes at `p` and `0`. -/
structure IsLog (p : ℕ) {K : Type*} [NormedField K] (f : K → K) : Prop where
  at_zero : f 0 = 0
  mul {x y : K} : x ≠ 0 → y ≠ 0 → f (x * y) = f x + f y
  at_p : f p = 0
  series {x : K} : ‖x‖ < 1 →
    HasSum (fun n : ℕ => (-1) ^ n * x ^ (n+1) / ((n : K) + 1)) (f (1+x))

/-- The normalized p-adic logarithm on `ℂ_[p]`. -/
def log {p : ℕ} [Fact p.Prime] : ℂ_[p] → ℂ_[p] :=
  Classical.epsilon (IsLog p)

/-- The radius of convergence of the p-adic exponential. -/
def expRadius (p : ℕ) : ℝ :=
  (p : ℝ) ^ (-1 / ((p : ℝ) - 1))

end PadicComplex

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open PadicComplex MvPolynomial

attribute [local instance 2000] Valued.completable

/-- The algebraic numbers, realized inside Cp. -/
abbrev cpAlg (p : ℕ) [Fact p.Prime] := algebraicClosure ℚ ℂ_[p]

open NumberField

/-- The finite primes of a number field over a given rational prime. -/
abbrev PrimeAbove (F : Type) [Field F] [NumberField F] (p : ℕ) :=
  {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal}

end OAI.NumberTheory.Transcendence.PadicLogarithms

end


