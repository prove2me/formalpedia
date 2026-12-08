-- Prove2me | Definitions.hex_c3.hex_43.Def_NLTMGauged_Soundness
-- name    : NLTMGauged_Soundness
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:04.648308+00:00
-- url     : https://prove2.me/theorems/c3437caf-f9dd-5d74-bc2a-1928f2cc51fc
-- title:
--   Local Hamiltonian families, operator soundness (Eq. (7)) and the hypothesis bundle of Theorem 3
-- statement:
--   A family is indexed by an infinite set $S\subseteq\mathbb N$ of sizes; the member of size $n$ acts on qubits $\{0,\dots,n-1\}$ with terms $h_{n,i}$, $i<m_n$, $H_n=\sum_ih_{n,i}$, $\mathcal C_n=\ker H_n$.
--   1. `IsLocalTerm h`: $0\le h\le I$. `TermsLocal h ℓ`: every term is supported on at most $\ell$ qubits. `TermsDegree h g`: every qubit lies in the support of at most $g$ terms.
--   2. `IsSound H m σ C` is operator soundness (7), $H/m\ge\sigma\Delta_{\mathcal C}/N$, written as $H-(\sigma m/N)\Delta_{\mathcal C}\succeq0$.
--   3. `IntrinsicCriterionHyp S m h Δ* σ* p` collects the hypotheses of Theorem 3: $S$ infinite; $0\le h_{n,i}\le I$; uniformly bounded supports; $\ker H_n\ne0$; $\Delta_*,\sigma_*>0$; (i) $d(\mathcal C_n)\ge\Delta_*n$; (ii) soundness with constant $\sigma_*$; (iii) $p_n$ prime, $p_n\mid\dim\mathcal C_n$, and $p_n\to\infty$ along $S$ (for every $B$ there is $n_0$ with $p_n\ge B$ for all $n\in S$, $n\ge n_0$).
--
--   **Formalization Note** Hypothesis (ii) is multiplied out by $m_n$, which avoids dividing by $m_n$; this is the form the paper's proof uses (Eq. (18)).
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Section 2.2, Eq. (7) and Theorem 3, p. 5

import Mathlib
import Definitions.hex_d2.hex_0a.Def_NLTMGauged_Code

/-!
# Local Hamiltonian families, operator soundness and the hypotheses of Theorem 3

arXiv:2609.40220v1, Section 2.2, Eq. (7) and Theorem 3, pp. 4-5 (PDF 6-7).

A family is indexed by an infinite set `S ⊆ ℕ` of sizes; the member of size `n` acts on the
qubits `Fin n` and has terms `h n i`, `i < m n`, with `H_n = Σ_i h_{n,i}` and ground space
`C_n = ker H_n`.

* `IsLocalTerm h`: `h` Hermitian with `0 ≤ h ≤ I`.
* `TermsLocal h ℓ`: every term is supported on at most `ℓ` qubits.
* `TermsDegree h g`: every qubit lies in the support of at most `g` terms.
* `IsSound H m σ C`: operator soundness `H/m ≥ σ Δ_C/N` (Eq. (7)), multiplied out by `m` as
  `H ≥ (σ m / N) Δ_C` (Loewner order), `N` the number of qubits.
* `IntrinsicCriterionHyp S m h Δ* σ* p`: the hypotheses of Theorem 3: infinite index set,
  terms `0 ≤ h ≤ I` with uniformly bounded supports, nonzero ground spaces, `Δ*, σ* > 0`,
  (i) `d(C_n) ≥ Δ* n`, (ii) soundness with constant `σ*`, (iii) a prime `p_n ∣ dim C_n` with
  `p_n → ∞` along `S`.
-/

open Matrix
open scoped ComplexOrder

namespace NLTMGauged

/-- A Hamiltonian term `0 ≤ h ≤ I`. -/
def IsLocalTerm {V : Type} [Fintype V] [DecidableEq V] (h : QOp V) : Prop :=
  h.PosSemidef ∧ (1 - h).PosSemidef

/-- The Hamiltonian `H = Σ_i h_i`. -/
def hamOf {V : Type} [Fintype V] {m : ℕ} (h : Fin m → QOp V) : QOp V :=
  ∑ i, h i

/-- Every term is supported on at most `ℓ` qubits. -/
noncomputable def TermsLocal {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (h : Fin m → QOp V)
    (ℓ : ℕ) : Prop :=
  ∀ i, (opSupport (d := fun _ : V => 2) (h i)).card ≤ ℓ

open scoped Classical in
/-- Every qubit lies in the support of at most `g` terms. -/
def TermsDegree {V : Type} [Fintype V] [DecidableEq V] {m : ℕ} (h : Fin m → QOp V) (g : ℕ) :
    Prop :=
  ∀ v : V, (Finset.univ.filter fun i => v ∈ opSupport (d := fun _ : V => 2) (h i)).card ≤ g

/-- Operator soundness (Eq. (7)) `H/m ≥ σ Δ_C/N`, written as `H − (σ m / N) Δ_C ≥ 0`. -/
noncomputable def IsSound {V : Type} [Fintype V] [DecidableEq V] (H : QOp V) (m : ℕ) (σ : ℝ)
    (C : Submodule ℂ ((V → Fin 2) → ℂ)) : Prop :=
  (H - (((σ * m / Fintype.card V : ℝ)) : ℂ) • distOp C).PosSemidef

/-- The hypotheses of Theorem 3 for the family `(S, m, h)` with constants `Δ*`, `σ*` and the
primes `p`. -/
def IntrinsicCriterionHyp (S : Set ℕ) (m : ℕ → ℕ) (h : (n : ℕ) → Fin (m n) → QOp (Fin n))
    (Δs σs : ℝ) (p : ℕ → ℕ) : Prop :=
  S.Infinite ∧
  (∀ n ∈ S, ∀ i, IsLocalTerm (h n i)) ∧
  (∃ ℓ : ℕ, ∀ n ∈ S, TermsLocal (h n) ℓ) ∧
  (∀ n ∈ S, matKer (hamOf (h n)) ≠ ⊥) ∧
  0 < Δs ∧ 0 < σs ∧
  -- (i) linear distance
  (∀ n ∈ S, ENNReal.ofReal (Δs * n) ≤ ((codeDistance (matKer (hamOf (h n))) : ℕ∞) : ENNReal)) ∧
  -- (ii) local testability (operator soundness)
  (∀ n ∈ S, IsSound (hamOf (h n)) (m n) σs (matKer (hamOf (h n)))) ∧
  -- (iii) growing prime factor
  (∀ n ∈ S, (p n).Prime ∧ p n ∣ Module.finrank ℂ (matKer (hamOf (h n)))) ∧
  (∀ B : ℕ, ∃ n₀ : ℕ, ∀ n ∈ S, n₀ ≤ n → B ≤ p n)

end NLTMGauged


