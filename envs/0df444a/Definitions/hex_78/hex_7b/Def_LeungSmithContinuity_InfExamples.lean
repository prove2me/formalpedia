-- Prove2me | Definitions.hex_78.hex_7b.Def_LeungSmithContinuity_InfExamples
-- name    : LeungSmithContinuity_InfExamples
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:39.616277+00:00
-- url     : https://prove2.me/theorems/787b81c3-628d-5e90-aeac-d72f2a7b0a6c
-- title:
--   The channels $\mathcal N$, $\mathrm{id}_n$, $\mathcal M_n$ of the Sec. V examples, Eqs. (39)-(42), (46)-(47)
-- statement:
--   Let $H=\overline{\mathrm{span}}\{|i\rangle\}_{i\ge0}$ and $H_+=\overline{\mathrm{span}}\{|i\rangle\}_{i\ge1}$; $\log$ is base 2.
--
--   1. $\mathcal N_A(X)=\mathrm{Tr}(X)\,|0\rangle\langle0|$ (Eq. (39): $\mathcal N(|i\rangle\langle j|)=\mathrm{Tr}(|i\rangle\langle j|)|0\rangle\langle0|$).
--   2. $\mathrm{id}_n(|i\rangle\langle j|)=|i\rangle\langle j|$ for $1\le i,j\le n$ and $=\mathrm{Tr}(|i\rangle\langle j|)|0\rangle\langle0|$ otherwise (Eqs. (41)-(42)), i.e. $\mathrm{id}_n(X)=P_nXP_n+\mathrm{Tr}((1-P_n)X)\,|0\rangle\langle0|$ with $P_n$ the projector onto $\mathrm{span}\{|1\rangle,\dots,|n\rangle\}$.
--   3. $\mathcal M^A_n=(1-\tfrac1{\log n})\mathcal N_A+\tfrac1{\log n}\mathrm{id}_n$ (Eq. (40)).
--   4. $\mathcal N_B(X)=\tfrac12\mathrm{Tr}(X)|0\rangle\langle0|+\tfrac12X$ (Eq. (46), $X$ viewed in $T(H)$ through $H_+\subseteq H$), and $\mathcal M^B_n=(1-\tfrac1{\log n})\mathcal N_B+\tfrac1{\log n}\mathrm{id}_n$ (Eq. (47)).
--
--   All maps go from $T(H_+)$ to $T(H)$.
--
--   **Formalization Note.** The maps are defined on all matrices by the linear formulas above, which extend the printed values on matrix units. $H_+$ is indexed by $\{i\in\mathbb N: i\ge1\}$.
-- source:
--   Leung, Smith, Continuity of quantum channel capacities, arXiv:0810.4931v2, Sec. V.A and V.B, Eqs. (39)-(42), (46)-(47), p. 8

import Mathlib
import Definitions.hex_d3.hex_e4.Def_LeungSmithContinuity_InfDim

/-!
# The channels of the Sec. V discontinuity examples

Leung, Smith, *Continuity of quantum channel capacities*, arXiv:0810.4931v2, Sec. V.A and V.B,
p. 8: "Let `H = Span{|i⟩}_{i=0}^∞`, and `H₊ = Span{|i⟩}_{i=1}^∞`. Consider the channels `N` and
`M_n : T(H₊) → T(H)` with `N(|i⟩⟨j|) = Tr(|i⟩⟨j|) |0⟩⟨0|` (39) and
`M_n = (1 − 1/log n) N + (1/log n) id_n` (40), where `id_n(|i⟩⟨j|) = |i⟩⟨j|` for `1 ≤ i, j ≤ n`
(41) `= Tr(|i⟩⟨j|) |0⟩⟨0|` otherwise (42)." (V.B): "`N(ρ) = ½ Tr(ρ) |0⟩⟨0| + ½ ρ` (46) …
`M_n = (1 − 1/log n) N + (1/log n) id_n` (47)."

`H₊` is `ℓ²` of the index type `Pos = {i : ℕ // 1 ≤ i}`, `H` is `ℓ²(ℕ)`. The maps are given on all
matrices by the linear formulas that extend (39), (41)-(42) and (46): `N(X) = Tr(X)|0⟩⟨0|`,
`id_n(X) = P_n X P_n + Tr((1 − P_n) X)|0⟩⟨0|` (`P_n` the projector on `span{|1⟩, …, |n⟩}`), and
`ρ ↦ ρ` is the inclusion `T(H₊) ⊆ T(H)`. `log` is base 2.
-/

noncomputable section

namespace LeungSmithContinuity.InfDim

attribute [local instance] Classical.propDecidable

/-- The index type of `H₊ = span{|i⟩ : i ≥ 1}`. -/
abbrev Pos : Type := {i : ℕ // 1 ≤ i}

/-- `X ↦ Tr(X) |0⟩⟨0|`, an operator on `H`. -/
def traceToVac (X : Matrix Pos Pos ℂ) : Matrix ℕ ℕ ℂ :=
  fun i j => if i = 0 ∧ j = 0 then trace X else 0

/-- The inclusion `T(H₊) ⊆ T(H)`: `|i⟩⟨j| ↦ |i⟩⟨j|`. -/
def includePos (X : Matrix Pos Pos ℂ) : Matrix ℕ ℕ ℂ :=
  fun i j => if h : 1 ≤ i ∧ 1 ≤ j then X ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- `id_n` of Eqs. (41)-(42): `|i⟩⟨j| ↦ |i⟩⟨j|` for `1 ≤ i, j ≤ n` and
`|i⟩⟨j| ↦ Tr(|i⟩⟨j|) |0⟩⟨0|` otherwise, extended linearly:
`id_n(X) = P_n X P_n + (∑_{k > n} X_{kk}) |0⟩⟨0|`. -/
def idn (n : ℕ) (X : Matrix Pos Pos ℂ) : Matrix ℕ ℕ ℂ :=
  fun i j =>
    (if h : (1 ≤ i ∧ i ≤ n) ∧ (1 ≤ j ∧ j ≤ n) then X ⟨i, h.1.1⟩ ⟨j, h.2.1⟩ else 0) +
    (if i = 0 ∧ j = 0 then ∑' k : Pos, (if n < k.1 then X k k else 0) else 0)

/-- Example V.A, Eq. (39): `N(|i⟩⟨j|) = Tr(|i⟩⟨j|) |0⟩⟨0|`. -/
def exA_N : Matrix Pos Pos ℂ → Matrix ℕ ℕ ℂ := traceToVac

/-- Example V.A, Eq. (40): `M_n = (1 − 1/log n) N + (1/log n) id_n`. -/
def exA_M (n : ℕ) (X : Matrix Pos Pos ℂ) : Matrix ℕ ℕ ℂ :=
  (((1 - 1 / Real.logb 2 n : ℝ)) : ℂ) • exA_N X + ((1 / Real.logb 2 n : ℝ) : ℂ) • idn n X

/-- Example V.B, Eq. (46): the 50% erasure channel `N(ρ) = ½ Tr(ρ) |0⟩⟨0| + ½ ρ`. -/
def exB_N (X : Matrix Pos Pos ℂ) : Matrix ℕ ℕ ℂ :=
  (1 / 2 : ℂ) • traceToVac X + (1 / 2 : ℂ) • includePos X

/-- Example V.B, Eq. (47): `M_n = (1 − 1/log n) N + (1/log n) id_n`. -/
def exB_M (n : ℕ) (X : Matrix Pos Pos ℂ) : Matrix ℕ ℕ ℂ :=
  (((1 - 1 / Real.logb 2 n : ℝ)) : ℂ) • exB_N X + ((1 / Real.logb 2 n : ℝ) : ℂ) • idn n X

end LeungSmithContinuity.InfDim


