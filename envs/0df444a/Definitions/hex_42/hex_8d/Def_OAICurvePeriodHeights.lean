-- Prove2me | Definitions.hex_42.hex_8d.Def_OAICurvePeriodHeights
-- name    : OAICurvePeriodHeights
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:20:44.016622+00:00
-- url     : https://prove2.me/theorems/428d151a-9fb4-5fc3-baa1-b9643ad00bed
-- title:
--   Finite places, local degrees and the absolute logarithmic height of a vector over a number field (OpenAI's curve-period subspace challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `CurvePeriodSubspace` that are not about the field of curve periods, in the namespace `OAI.NumberTheory.Transcendence.CurvePeriods`; $K$ is a number field throughout.
--
--   **A local instance made global** (`primeFact`). For a prime `p : Nat.Primes`, the instance `Fact p.val.Prime`, so that `PadicAlgCl p` (an algebraic closure of $\mathbb Q_p$) can be written for such a `p`.
--
--   **Finite places** (`FinitePrime K`). The nonzero prime ideals of the ring of integers $\mathcal O_K$ (`HeightOneSpectrum (𝓞 K)`).
--
--   **The prime below** (`primeBelow v`). For a finite place $v$, the rational prime $p$ with $v \cap \mathbb Z = p\mathbb Z$, given as the absolute norm of $v \cap \mathbb Z$ and packaged as `Nat.Primes`.
--
--   **Local degree** (`localDegree v`). The ramification index times the inertia degree of $v$ over $\mathbb Z$: $e(v|p)\,f(v|p)$, the degree of the completion $K_v$ over $\mathbb Q_p$.
--
--   **Finite absolute values** (`finiteAbs v x`). The $v$-adic absolute value of $x \in K$ from Mathlib's finite place attached to $v$ (normalized by the absolute norm of $v$), raised to the power $1/\mathrm{localDegree}(v)$. Its restriction to $\mathbb Q$ is the usual $p$-adic absolute value, $|p|_v = p^{-1}$.
--
--   **Height** (`logHeight x`). For a vector $x = (x_i)_{i \in d}$ over $K$, the finite sum (`finsum`, which would be $0$ if its support were infinite) over the infinite places $w$ and the finite places $v$ of
--   $$\frac{\mathrm{mult}(w)}{[K:\mathbb Q]} \log \max_i w(x_i) \qquad\text{and}\qquad \frac{\mathrm{localDegree}(v)}{[K:\mathbb Q]} \log \max_i |x_i|_v,$$
--   with $\mathrm{mult}(w)$ the multiplicity of the infinite place ($1$ for real, $2$ for complex). This is the absolute logarithmic projective height of the point $[x]$. It is $0$ at $x = 0$ (all maxima are $0$ and $\log 0 = 0$ in Lean).
--
--   Source: OpenAI's openai/math, result family 382, comparator challenge `lean/ComparatorChallenges/CurvePeriodSubspace.lean` at commit 0a7d702 (Apache License 2.0), the declarations after `curvePeriodField` and before the theorems, copied with two changes: the import `public import Mathlib` is narrowed to the Mathlib modules used (and the `module` header and `@[expose] public section` wrapper are replaced by `noncomputable section`), and OpenAI's `local instance primeFact` is declared `instance`, because a local instance is not visible in a file that imports this bundle and the statements `projective_subspace` and `integer_subspace` need it for `PadicAlgCl`. The declarations elaborate to the same terms as with all of Mathlib. OpenAI's docstrings are kept. The family's Lean scope description ([lean/docs/382.md](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md)) says only "Lean also proves the subspace theorem with coefficients in $F$ at the infinite places and algebraic coefficients at the selected finite places."
-- source:
--   OpenAI Math Release (December 12, 2026), result family 382, Lean scope description https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md (the scope paragraph on the subspace theorem); comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/CurvePeriodSubspace.lean, Apache License 2.0

import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.TotallySplit

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open NumberField IsDedekindDomain
open scoped Classical

instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩

variable {K : Type} [Field K] [NumberField K]

/-- Finite places of K, indexed by nonzero prime ideals. -/
abbrev FinitePrime (K : Type) [Field K] [NumberField K] := HeightOneSpectrum (𝓞 K)

def primeBelow (v : FinitePrime K) : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩

def localDegree (v : FinitePrime K) : ℕ :=
  v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ

/-- Absolute value extending the usual p-adic absolute value on ℚ. -/
def finiteAbs (v : FinitePrime K) (x : K) : ℝ :=
  (FinitePlace.equivHeightOneSpectrum.symm v).val x ^ (localDegree v : ℝ)⁻¹

/-- Absolute logarithmic projective height, summing over all places. -/
def logHeight {d : Type} (x : d → K) : ℝ :=
  ∑ᶠ v : InfinitePlace K ⊕ FinitePrime K, Sum.elim
    (fun w => (w.mult : ℝ) / Module.finrank ℚ K * Real.log (⨆ i, w.val (x i)))
    (fun w => (localDegree w : ℝ) / Module.finrank ℚ K * Real.log (⨆ i, finiteAbs w (x i))) v

end OAI.NumberTheory.Transcendence.CurvePeriods


