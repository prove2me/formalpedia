-- Prove2me | Definitions.hex_6b.hex_d1.Def_DelegUnique_measCCE
-- name    : DelegUnique_measCCE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:29.176493+00:00
-- url     : https://prove2.me/theorems/6bd12994-53e6-54dc-b4d2-762579e6ed63
-- title:
--   Games with measurable action sets: CCE, IRCP and maximin strategies
-- statement:
--   Action sets $A_i$ are measurable spaces and profiles carry the product $\sigma$-algebra (p. 9). Utilities are **bounded measurable** when each $u_i$ is measurable and bounded.
--
--   - **CCE**: probability measures $\mu$ on $A$ under which expected utilities are well defined ($u_i$ and every $a \mapsto u_i(a'_i, a_{-i})$ are $\mu$-integrable, the convention of p. 20) and $\int u_i(a'_i, a_{-i})\,d\mu \le \int u_i\,d\mu$ for every $i$ and $a'_i$. For bounded measurable utilities the integrability clauses hold automatically.
--   - **IRCP**: probability measures $\mu$ with $u_i$ integrable and $\int u_i\,d\mu \ge \sup_{\nu \in P(A_i)} \inf_{a_{-i}} \int u_i(a_i, a_{-i})\,d\nu(a_i)$ for every $i$, written as: every level $c$ that some probability measure $\nu$ on $A_i$ guarantees against all pure $a_{-i}$ is at most $\int u_i\,d\mu$.
--   - A **maximin strategy** of player $i$: a probability measure on $A_i$ attaining the sup–inf level, i.e. guaranteeing every level that some mixed strategy guarantees.
-- source:
--   Fedor Sandomirskiy and Ben Wincelberg, Delegation in Strategic Environments and Equilibrium Uniqueness, arXiv:2602.21470v1, Section 2, p. 9; Section 4, p. 20

import Mathlib

/-!
# Games with measurable action sets: CCE, IRCP and maximin strategies

Sandomirskiy and Wincelberg, arXiv:2602.21470v1, Section 2, p. 9: "The notions of CCE and IRCP
extend straightforwardly to games with continuum action spaces, provided action sets are
measurable and utilities are measurable and bounded. … summation is replaced with integration and
the maximin level of IRCP is replaced with the supinf level." Section 4, p. 20: boundedness "is only
used to ensure that expected utilities with respect to µ are well defined".

Players form a finite type `ι`; player `i`'s action set is the measurable space `A i`; profiles
`∀ i, A i` carry the product σ-algebra; distributions are probability measures.
-/

namespace DelegUnique

open MeasureTheory

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, MeasurableSpace (A i)]

/-- Measurable and bounded utilities (p. 9). -/
def IsBoundedMeasurableGame (u : ι → (∀ i, A i) → ℝ) : Prop :=
  ∀ i, Measurable (u i) ∧ ∃ C : ℝ, ∀ a, |u i a| ≤ C

/-- **Coarse correlated equilibria** of a game with measurable action sets: probability measures
`μ` on `∏ A_i` under which the expected utilities are well defined (`u_i` and every
`a ↦ u_i(a'_i, a_{-i})` are `μ`-integrable) and `∫ u_i(a'_i, a_{-i}) dμ ≤ ∫ u_i dμ` for every
player `i` and every `a'_i ∈ A_i`. For bounded measurable utilities the integrability clauses hold
automatically. -/
def measCCE (u : ι → (∀ i, A i) → ℝ) : Set (Measure (∀ i, A i)) :=
  {μ | IsProbabilityMeasure μ ∧ ∀ i : ι, Integrable (u i) μ ∧
    ∀ b : A i, Integrable (fun a => u i (Function.update a i b)) μ ∧
      ∫ a, u i (Function.update a i b) ∂μ ≤ ∫ a, u i a ∂μ}

/-- `∫ u_i(b, a_{-i}) dν(b)`: player `i` plays the mixed strategy `ν` against the pure profile
`a_{-i}` (the `i`-th coordinate of `a` is ignored). -/
def mixedAgainstM (u : ι → (∀ i, A i) → ℝ) (i : ι) (ν : Measure (A i)) (a : ∀ j, A j) : ℝ :=
  ∫ b, u i (Function.update a i b) ∂ν

/-- The mixed strategy `ν ∈ P(A_i)` guarantees player `i` the level `c`:
`inf_{a_{-i}} ∫ u_i(·, a_{-i}) dν ≥ c`. -/
def GuaranteesM (u : ι → (∀ i, A i) → ℝ) (i : ι) (ν : Measure (A i)) (c : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ a : ∀ j, A j, c ≤ mixedAgainstM u i ν a

/-- **Individually rational correlated profiles** with measurable action sets (pp. 8–9):
probability measures `μ` with `u_i` integrable and
`∫ u_i dμ ≥ sup_{ν ∈ P(A_i)} inf_{a_{-i}} ∫ u_i(a_i, a_{-i}) dν(a_i)` for every `i`, written as:
every level `c` guaranteed by some mixed strategy of `i` is at most `∫ u_i dμ`. -/
def measIRCP (u : ι → (∀ i, A i) → ℝ) : Set (Measure (∀ i, A i)) :=
  {μ | IsProbabilityMeasure μ ∧ ∀ i : ι, Integrable (u i) μ ∧
    ∀ (ν : Measure (A i)) (c : ℝ), GuaranteesM u i ν c → c ≤ ∫ a, u i a ∂μ}

/-- `ν` is a **maximin strategy** of player `i` (p. 16): a probability measure on `A_i` attaining
the sup–inf level, i.e. every level guaranteed by some mixed strategy is guaranteed by `ν`. -/
def IsMaximinStrategy (u : ι → (∀ i, A i) → ℝ) (i : ι) (ν : Measure (A i)) : Prop :=
  IsProbabilityMeasure ν ∧
    ∀ (ν' : Measure (A i)) (c : ℝ), GuaranteesM u i ν' c → GuaranteesM u i ν c

end

end DelegUnique


