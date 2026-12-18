-- Prove2me | Definitions.hex_c5.hex_0e.Def_InterviewSched_Instance
-- name    : InterviewSched_Instance
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:34.398264+00:00
-- url     : https://prove2.me/theorems/c50e7620-41a5-55e3-a4d0-359b478a0754
-- title:
--   Section 2.1 — matching-with-interviews instances, value tables, product law, ex-ante (almost) equivalence
-- statement:
--   An instance has $n\ge2$ applicants and $m\ge2$ positions (indexed by `Fin n`, `Fin m`). Applicant $a_i$'s prior $F_{i,j}$ for position $p_j$ and position $p_j$'s prior $G_{j,i}$ for $a_i$ are atomless probability measures on $\mathbb R$ supported in $[0,B]$, with means $V_{i,j}$, $U_{j,i}$ and (standing assumption, p. 6) $\Pr[v>V_{i,j}]=\Pr[u>U_{j,i}]=1/2$. A realization is a value table $\omega=(v,u)$; its law $\mu_I$ makes all $2nm$ values independent with $v_{i,j}\sim F_{i,j}$, $u_{j,i}\sim G_{j,i}$; an interview of $(a_i,p_j)$ reveals $(v_{i,j},u_{j,i})$. Applicants (positions) view the other side as ex-ante equivalent when all $V_{i,j}$ (all $U_{j,i}$) are equal; bilateral when both. Positions view applicants as ex-ante almost equivalent with parameters $\varphi_U,\varphi_L$ when some $U_H>U_{j,i}>U_L$ have $\Pr[u>U_H]=1/2-\varphi_U$ and $\Pr[u<U_L]=1/2-\varphi_L$ for all $i,j$.
--
--   **Formalization Note.** Sampling each interview's values when it happens has the same law as reading them from a pre-drawn table, so every algorithm is a deterministic function of $\omega$. "Continuous" is encoded as atomless (every singleton has measure 0).
-- source:
--   arXiv:2602.20358v2, Section 2.1, pp. 5-6; Section F.1, p. 53

import Mathlib

set_option autoImplicit false

namespace InterviewSched

open MeasureTheory

/-! Matching-with-interviews instances, arXiv:2602.20358v2, Section 2.1 (pp. 5-6), with the
standing assumption `ρ_{i,j} = η_{j,i} = 1/2` (p. 6), ex-ante equivalence (p. 6) and ex-ante
almost equivalence (Section F.1, p. 53). -/

/-- A realization of all interview results: `ω.1 i j` is the value `v_{i,j}` of applicant `a_i`
for position `p_j`, and `ω.2 j i` is the value `u_{j,i}` of position `p_j` for applicant `a_i`.
An interview of `(a_i, p_j)` reveals `(ω.1 i j, ω.2 j i)`. Applicants are `Fin n`, positions
`Fin m` (indices matter: Algorithm 1 breaks ties by index). -/
abbrev ValueTable (n m : ℕ) := (Fin n → Fin m → ℝ) × (Fin m → Fin n → ℝ)

/-- A matching-with-interviews instance `I = (A, P, F, G)` (Section 2.1, p. 5):
`n ≥ 2` applicants and `m ≥ 2` positions; the prior `F_{i,j}` of applicant `a_i` for position
`p_j` and the prior `G_{j,i}` of position `p_j` for applicant `a_i` are continuous (atomless)
probability measures on `ℝ` supported on a bounded set of non-negative numbers (`[0, bound]`),
and (standing assumption, p. 6) each prior's mean is its median:
`Pr_{v∼F_{i,j}}[v > V_{i,j}] = Pr_{u∼G_{j,i}}[u > U_{j,i}] = 1/2`. -/
structure Instance (n m : ℕ) where
  /-- `F_{i,j}`: applicant `a_i`'s prior on her value for position `p_j` -/
  F : Fin n → Fin m → ProbabilityMeasure ℝ
  /-- `G_{j,i}`: position `p_j`'s prior on its value for applicant `a_i` -/
  G : Fin m → Fin n → ProbabilityMeasure ℝ
  two_le_n : 2 ≤ n
  two_le_m : 2 ≤ m
  /-- a common bound of the supports -/
  bound : ℝ
  F_support : ∀ i j, (F i j : Measure ℝ) (Set.Icc 0 bound)ᶜ = 0
  G_support : ∀ j i, (G j i : Measure ℝ) (Set.Icc 0 bound)ᶜ = 0
  F_noAtoms : ∀ i j x, (F i j : Measure ℝ) {x} = 0
  G_noAtoms : ∀ j i x, (G j i : Measure ℝ) {x} = 0
  /-- `ρ_{i,j} = 1/2` -/
  F_median : ∀ i j, (F i j : Measure ℝ) {x | ∫ y, y ∂(F i j : Measure ℝ) < x} = 1 / 2
  /-- `η_{j,i} = 1/2` -/
  G_median : ∀ j i, (G j i : Measure ℝ) {x | ∫ y, y ∂(G j i : Measure ℝ) < x} = 1 / 2

namespace Instance

variable {n m : ℕ}

/-- `V_{i,j}`, the expected value of `F_{i,j}`. -/
noncomputable def V (I : Instance n m) (i : Fin n) (j : Fin m) : ℝ :=
  ∫ x, x ∂(I.F i j : Measure ℝ)

/-- `U_{j,i}`, the expected value of `G_{j,i}`. -/
noncomputable def U (I : Instance n m) (j : Fin m) (i : Fin n) : ℝ :=
  ∫ x, x ∂(I.G j i : Measure ℝ)

/-- The law `μ_I` of the value table: all `2nm` values are independent, `v_{i,j} ∼ F_{i,j}` and
`u_{j,i} ∼ G_{j,i}` (Section 2.2, p. 6: "a pair of samples, one from `F_{i,j}` … and the other
from `G_{j,i}`"; different interviews are independent). Expectations and probabilities of
algorithm outputs are taken under this law. -/
noncomputable def law (I : Instance n m) : Measure (ValueTable n m) :=
  (Measure.pi fun i => Measure.pi fun j => (I.F i j : Measure ℝ)).prod
    (Measure.pi fun j => Measure.pi fun i => (I.G j i : Measure ℝ))

/-- Applicants view positions as ex-ante equivalent: `V_{i,j} = V` for all `i, j` (p. 6). -/
def ApplicantsExAnteEquiv (I : Instance n m) : Prop :=
  ∃ V0 : ℝ, ∀ i j, I.V i j = V0

/-- Positions view applicants as ex-ante equivalent: `U_{j,i} = U` for all `i, j` (p. 6). -/
def PositionsExAnteEquiv (I : Instance n m) : Prop :=
  ∃ U0 : ℝ, ∀ j i, I.U j i = U0

/-- Bilaterally ex-ante equivalent: both sides view the other as ex-ante equivalent (p. 6). Only
the means coincide; the priors themselves may differ. -/
def BilaterallyExAnteEquiv (I : Instance n m) : Prop :=
  I.ApplicantsExAnteEquiv ∧ I.PositionsExAnteEquiv

/-- Positions view applicants as ex-ante almost equivalent with parameters `φU, φL`, witnessed
by thresholds `U_H, U_L` (Section F.1, p. 53): for all `i, j`, `U_H > U_{j,i} > U_L`,
`Pr_{u∼G_{j,i}}[u > U_H] = 1/2 − φU` and `Pr_{u∼G_{j,i}}[u < U_L] = 1/2 − φL`. -/
def PositionsAlmostEquivWith (I : Instance n m) (φU φL UH UL : ℝ) : Prop :=
  ∀ j i, UL < I.U j i ∧ I.U j i < UH ∧
    (I.G j i : Measure ℝ) {u | UH < u} = ENNReal.ofReal (1 / 2 - φU) ∧
    (I.G j i : Measure ℝ) {u | u < UL} = ENNReal.ofReal (1 / 2 - φL)

/-- Positions view applicants as ex-ante almost equivalent with parameters `φU, φL`
(Section F.1, p. 53): some thresholds `U_H, U_L` witness `PositionsAlmostEquivWith`. -/
def PositionsAlmostEquiv (I : Instance n m) (φU φL : ℝ) : Prop :=
  ∃ UH UL : ℝ, I.PositionsAlmostEquivWith φU φL UH UL

end Instance

end InterviewSched


