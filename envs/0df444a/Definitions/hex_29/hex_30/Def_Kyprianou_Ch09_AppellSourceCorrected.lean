-- Prove2me | Definitions.hex_29.hex_30.Def_Kyprianou_Ch09_AppellSourceCorrected
-- name    : Kyprianou_Ch09_AppellSourceCorrected
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-02T14:18:20.05653+00:00
-- url     : https://prove2.me/theorems/293081f7-fbaa-5128-b5fa-7e5ce9a190db
-- title:
--   Lemma 9.8 corrected — polynomial-form Appell hypothesis family
-- statement:
--   Corrected formal interface for Kyprianou (2006), Definition 9.5 and Lemma 9.8 (Chapter 9, printed pp. 250-251, PDF pp. 258-259).
--
--   The card publishes two declarations:
--
--   1. `Kyprianou.Ch09.C1.IsAppellUpToPolynomial` — the finite-order Appell hypothesis family on a probability space $(\Omega,\mathcal F,P)$ with random variable $Y$, order $n \ge 1$, and family $Q : \mathbb N \to \mathbb R \to \mathbb R$. It requires exactly four clauses:
--
--      - $Q_0(x) = 1$ for every real $x$;
--      - (polynomial-form clause) for every $k < n$ there are real coefficients $(a_i)_{0 \le i \le k+1}$ with $Q_{k+1}(x) = \sum_{i=0}^{k+1} a_i x^i$ for every real $x$;
--      - the Appell ladder $\frac{d}{dx}Q_{k+1}(x) = (k+1)\,Q_k(x)$ for every $k < n$ and every real $x$;
--      - centring: $\mathbb E[Q_k(Y)] = 0$ with $Q_k(Y)$ integrable, for $1 \le k \le n$.
--
--   2. `Kyprianou.Ch09.C1.lemma98_appellMeanValue_StatementPolynomial` — Lemma 9.8 under this family: if $Y \ge 0$ a.s., $\mathbb E[Y^n] < \infty$, $n \ge 1$, and $Q$ satisfies `IsAppellUpToPolynomial`, then for every real $x$,
--
--   $$
--   \mathbb E[\,Q_n(x + Y)\,] = x^n.
--   $$
--
--   Mathematical role: this is the corrected replacement interface for the falsified function-form family `B1.IsAppellUpTo`. The original formalization stated the ladder with Mathlib's bare `deriv`, which returns the junk value $0$ at non-differentiability points; a branch function could then carry an undetected upward jump at a zero of $Q_k$ while satisfying the ladder everywhere, and the shifted evaluation $Q_n(x+Y)$ detects the jump. This is the machine-checked countermodel on `Kyprianou.Ch09.stageC_result_9_8` (accepted disproofs 5b098ce1 and de7f0b27). In the source, the Appell polynomials of Definition 9.5 are polynomials, so the polynomial-form clause makes the ladder genuine without changing any other part of the statement.
--
--   The alias `Kyprianou.Ch09.certificate_result_9_8_corrected.{u}` packages the corrected Lemma 9.8 proposition at any universe $u$ as the replacement seventh conjunct of the chapter parent `Kyprianou.Ch09.stageC_completeChapterNine`.
-- source:
--   Kyprianou (2006), Introductory Lectures on Fluctuations of Lévy Processes with Applications, Chapter 9: Definition 9.5 (printed p. 250, PDF p. 258) and Lemma 9.8 (printed p. 251, PDF p. 259); polynomial-form correction motivated by the machine-checked disproofs of Kyprianou.Ch09.stageC_result_9_8 (submissions 5b098ce1, de7f0b27) and of the parent Kyprianou.Ch09.stageC_completeChapterNine (submission 9ed99fed-3e8b-44c9-bdf5-a70c554092c5).

import Mathlib
set_option autoImplicit false
open MeasureTheory

namespace Kyprianou.Ch09.C1

/-! ### Corrected polynomial-form Appell hypothesis family

The original formalization of Definition 9.5 (`B1.IsAppellUpTo` in
Definitions.Def_Kyprianou_Ch09_AppellSource) demanded
`deriv (Q (k + 1)) x = (k + 1) * Q k x` for bare functions `Q : ℕ → ℝ → ℝ`.
Mathlib's `deriv` returns the junk value `0` at every point of
non-differentiability, so a branch function could carry an undetected
upward jump at a zero of `Q k` while satisfying the ladder constraint
everywhere; the shifted evaluation `Q n (x + Y)` then detects the jump and
the mean-value identity fails. This is the machine-checked countermodel
recorded on Kyprianou.Ch09.stageC_result_9_8 (accepted disproofs
5b098ce1 and de7f0b27).

The correction follows the source: the Appell polynomials of Definition 9.5
are polynomials, so each `Q (k + 1)` is here additionally hypothesized to
agree everywhere with a polynomial of degree at most `k + 1`. On that
hypothesis family `deriv` is genuine and the ladder constraint binds
everywhere; no other clause of the source statement is changed. -/

/-- Corrected finite-order version of Definition 9.5, represented on an
actual probability space: identical to `B1.IsAppellUpTo` except that the
second clause requires each `Q (k + 1)` to agree everywhere with a
polynomial of degree at most `k + 1`. -/
def IsAppellUpToPolynomial {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Y : Ω → ℝ) (n : ℕ) (Q : ℕ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, Q 0 x = 1) ∧
  (∀ k : ℕ, k < n → ∃ a : ℕ → ℝ, ∀ x : ℝ,
      Q (k + 1) x = ∑ i ∈ Finset.range (k + 2), a i * x ^ i) ∧
  (∀ k : ℕ, k < n → ∀ x : ℝ,
      deriv (Q (k + 1)) x = (k + 1 : ℝ) * Q k x) ∧
  (∀ k : ℕ, 1 ≤ k → k ≤ n →
      Integrable (fun ω => Q k (Y ω)) P ∧
      (∫ ω, Q k (Y ω) ∂P) = 0)

/-- Kyprianou (2006), Lemma 9.8, printed page 251/PDF 259:
the complete translated nth-order Appell mean-value property, under the
corrected polynomial-form hypothesis family `IsAppellUpToPolynomial`.
Source-faithful authoring goal; proof remains OPEN, this is not an
importable Prove2Me theorem or proof of the proposition. -/
def lemma98_appellMeanValue_StatementPolynomial
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : Prop :=
  ∀ (Y : Ω → ℝ) (hY : Measurable Y)
    (n : ℕ) (hn : 1 ≤ n)
    (hYnonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω)
    (hYmoment : Integrable (fun ω => (Y ω) ^ n) P)
    (Q : ℕ → ℝ → ℝ) (hQ : IsAppellUpToPolynomial P Y n Q)
    (x : ℝ),
    (∫ ω, Q n (x + Y ω) ∂P) = x ^ n

end Kyprianou.Ch09.C1

namespace Kyprianou.Ch09

universe u

/-- Canonical corrected full source proposition of Lemma 9.8. This
declaration has no proof and has not been proved as a Prove2Me theorem. -/
noncomputable def appellMeanValuePolynomial : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P],
    Kyprianou.Ch09.C1.lemma98_appellMeanValue_StatementPolynomial P

/-- Corrected certificate for result 9.8: the polynomial-form hypothesis
family closes the junk-value-deriv loophole of `certificate_result_9_8`.
Intended replacement seventh conjunct for the falsified parent
Kyprianou.Ch09.stageC_completeChapterNine. -/
noncomputable def certificate_result_9_8_corrected : Prop :=
  appellMeanValuePolynomial.{u}

/-- Kernel-level definitional parity for the corrected certificate. -/
theorem certificate_result_9_8_corrected_eq :
    certificate_result_9_8_corrected.{u} = appellMeanValuePolynomial.{u} := rfl

end Kyprianou.Ch09


