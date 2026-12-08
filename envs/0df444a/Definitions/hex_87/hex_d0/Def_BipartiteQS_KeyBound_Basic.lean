-- Prove2me | Definitions.hex_87.hex_d0.Def_BipartiteQS_KeyBound_Basic
-- name    : BipartiteQS_KeyBound_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:40.619143+00:00
-- url     : https://prove2.me/theorems/87d064ba-8175-5f6b-972b-db615b75ebf9
-- title:
--   Distillable entanglement $E_D$ (Table 3.1), bound entangled states, PPT operations and the property PPT Mon (Table 3.2)
-- statement:
--   All Hilbert spaces are finite-dimensional; a bipartite operator on $\mathcal H_A\otimes\mathcal H_B$ is a complex matrix indexed by $\alpha\times\beta$ for finite types $\alpha,\beta$ (Alice's index first). States are positive semidefinite with trace one; logarithms are to base 2. The objects are built on the published `AntisymEnt` library (states, $\rho^{\otimes n}$ across $A^n|B^n$, the ebit $\Phi^+$, the trace norm, finite-round two-way LOCC channels, separable and PPT states, the partial transpose, and the squashed entanglement $E_{sq}$ of Definition 4.1).
--
--   * **Trace distance** (eq. (6), p. xvi): $\delta(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1$.
--   * **Distillable entanglement** (Table 3.1, p. 93): $E_D(\rho)=\lim_{\epsilon\to0}\limsup_{n\to\infty}\sup\{\tfrac mn : \exists\,\Lambda\in\mathrm{LOCC},\ \delta(\Phi^{+\otimes m},\Lambda(\rho^{\otimes n}))\le\epsilon\}$, valued in $[0,\infty]$; the $\epsilon$-limit is the infimum over $\epsilon>0$ (the rate decreases with $\epsilon$).
--   * **Bound entangled** (p. 88, Definition 3.1): $\rho$ is a state, $\rho$ is not separable (entangled), and $E_D(\rho)=0$.
--   * **PPT operation** (§3.2.2, p. 102): a finite instrument $\rho\mapsto\{p_j,\rho_j\}$, $p_j=\operatorname{Tr}\Lambda_j(\rho)$, $\rho_j=\Lambda_j(\rho)/p_j$, with each $\Lambda_j(X)=\sum_kK_{jk}XK_{jk}^\dagger$ completely positive, $\sum_{j,k}K_{jk}^\dagger K_{jk}=1$ (trace preserving in total), that transforms PPT states into PPT states: $\Lambda_j(\rho)^\Gamma\ge0$ for every state $\rho$ with $\rho^\Gamma\ge0$ and every $j$.
--   * A **bipartite measure** assigns a value in $[0,\infty]$ to every operator on every finite bipartite system.
--   * **PPT Mon** (Table 3.2, p. 103): for every PPT operation and every state $\rho$, $E(\rho)\ge\sum_jp_jE(\rho_j)$ (an outcome with $p_j=0$ contributes $0$).
--   * $E_{sq}$ as a bipartite measure.
--
--   **Formalization Note** Table 3.1 prints $E_D=\lim_{\epsilon\to0}\inf_{\Lambda}\{\frac mn\mid\delta(P_{\psi^-}^{\otimes n},\Lambda(\rho^{\otimes m}))\le\epsilon\}$; there $m$ counts copies of $\rho$ and $n$ singlets (the roles of $m$ and $n$ are swapped relative to the $K_D$ and $E_C$ rows), so the printed infimum is the number of copies consumed per singlet, the reciprocal of a distillation rate, and $E_D=0$ could not express that no singlets can be extracted. The definition uses the standard rate of [BDSW96] — $m$ maximally entangled pairs from $n$ copies, rate $m/n$ maximised — as Definition 3.6 (p. 98) does for the key, with $\limsup$ in $n$. The target pair is $\Phi^+$ rather than $\psi^-$; they differ by a local unitary, so the rates agree.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, eq. (6), p. xvi; Definition 3.1, p. 89; p. 88; Table 3.1, p. 93; §3.2.2, p. 102; Table 3.2, p. 103

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_24.hex_97.Def_AntisymEnt_LOCC
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures

/-!
# Distillable entanglement, bound entanglement, PPT operations and PPT monotones

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1: trace distance eq. (6), p. xvi (PDF 17); Definition 3.1, p. 89
(PDF 116); bound entangled states, p. 88 (PDF 115); Table 3.1, p. 93 (PDF 120); PPT operations,
§3.2.2, p. 102 (PDF 129); PPT Mon, Table 3.2, p. 103 (PDF 130).

Conventions (thesis, pp. x, xviii): all Hilbert spaces are finite-dimensional; a bipartite
operator on `H_A ⊗ H_B` is a matrix indexed by `α × β` (Alice's index first); logarithms are to
base 2. The objects are built on the published library of Christandl–Schuch–Winter
(`AntisymEnt`): states `AntisymEnt.IsState` (positive semidefinite, trace one), `ρ^{⊗n}` across
`A^n | B^n` (`AntisymEnt.bipPow`), the ebit `AntisymEnt.ebit` (`(|00⟩ + |11⟩)/√2`), the
unhalved trace norm `AntisymEnt.traceNorm`, finite-round LOCC channels `AntisymEnt.IsLOCC`,
separable states `AntisymEnt.sepStates` (convex hull of product states), PPT states
`AntisymEnt.pptStates`, the partial transpose `AntisymEnt.ptransposeB`, and the squashed
entanglement `AntisymEnt.squashedEnt` (Definition 4.1: infimum of `½ I(A;B|E)` in bits over all
finite-dimensional extensions, valued in `[0, ∞]`).

**Distillable entanglement (Table 3.1).** The table prints
`E_D = lim_{ε→0} inf_{Λ∈LOCC} {m/n | δ(P_{ψ⁻}^{⊗n}, Λ((ρ^{AB})^{⊗m})) ≤ ε}`; read as the optimal
number `m` of maximally entangled pairs per copy, obtained by LOCC from `n` copies of `ρ`
(sup of `m/n`, as in Definition 3.6 for the key, p. 98), asymptotically in `n` (`limsup`, the larger
value `E_D⁺`), with `δ(ρ, σ) = ½ ‖ρ − σ‖₁` (eq. (6)). The target pair is the ebit `Φ⁺` instead of
the singlet `ψ⁻`; the two differ by a local unitary, so the rates are the same.
-/

noncomputable section

open Matrix Filter
open scoped ENNReal ComplexOrder

namespace BipartiteQS.KeyBound

/-- Eq. (6), p. xvi: the trace distance `δ(ρ, σ) = ½ ‖ρ − σ‖₁`. -/
def traceDist {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  AntisymEnt.traceNorm (ρ - σ) / 2

/-- Table 3.1: an LOCC map `Λ` takes `n` copies of `ρ` (across `A^n | B^n`) to within trace
distance `ε` of `m` ebits `Φ⁺^{⊗m}` (across `(ℂ²)^{⊗m} | (ℂ²)^{⊗m}`). -/
def DistFeasible {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (ε : ℝ) (n m : ℕ) : Prop :=
  ∃ Λ : Matrix ((Fin n → α) × (Fin n → β)) ((Fin n → α) × (Fin n → β)) ℂ →
      Matrix ((Fin m → Fin 2) × (Fin m → Fin 2)) ((Fin m → Fin 2) × (Fin m → Fin 2)) ℂ,
    AntisymEnt.IsLOCC Λ ∧
      traceDist (AntisymEnt.bipPow AntisymEnt.ebit m) (Λ (AntisymEnt.bipPow ρ n)) ≤ ε

/-- `sup { m/n : DistFeasible ρ ε n m }` in `[0, ∞]`: the best number of ebits per copy. -/
def distRate {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) (ε : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (_ : DistFeasible ρ ε n m), (m : ℝ≥0∞) / (n : ℝ≥0∞)

/-- Distillable entanglement `E_D` [BDSW96] (Table 3.1, p. 93):
`E_D(ρ) = lim_{ε→0} limsup_{n→∞} sup { m/n : δ(Φ⁺^{⊗m}, Λ(ρ^{⊗n})) ≤ ε, Λ LOCC }`.
The rate is nonincreasing as `ε` decreases, so the `ε`-limit is the infimum over `ε > 0`. -/
def distEnt {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) : ℝ≥0∞ :=
  ⨅ (ε : ℝ) (_ : 0 < ε), limsup (fun n : ℕ => distRate ρ ε n) atTop

/-- Definition 3.1 (p. 89) and p. 88: `ρ` is a bound entangled state: a state that is
entangled (not separable) and from which no maximally entangled pairs can be distilled,
`E_D(ρ) = 0`. -/
def IsBoundEntangled {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (ρ : Matrix (α × β) (α × β) ℂ) : Prop :=
  AntisymEnt.IsState ρ ∧ ρ ∉ AntisymEnt.sepStates α β ∧ distEnt ρ = 0

/-- §3.2.2, p. 102: a PPT operation `ρ ↦ {p_j, ρ_j}` with finitely many outcomes `j`,
`p_j = Tr Λ_j(ρ)`, `ρ_j = Λ_j(ρ)/p_j`: each `Λ_j` is completely positive (Kraus form
`Λ_j(X) = Σ_k K_{jk} X K_{jk}†`), `Σ_j Λ_j` is trace preserving (`Σ_{j,k} K_{jk}† K_{jk} = 1`), and
the operation transforms PPT states into PPT states: for every state `ρ` whose partial transpose
is positive, the partial transpose of `Λ_j(ρ)` is positive for every outcome `j`. -/
def IsPPTInstrument {α β α' β' J : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype α'] [Fintype β'] [Fintype J]
    (Λ : J → Matrix (α × β) (α × β) ℂ → Matrix (α' × β') (α' × β') ℂ) : Prop :=
  ∃ (r : ℕ) (K : J → Fin r → Matrix (α' × β') (α × β) ℂ),
    (∀ j X, Λ j X = ∑ k, K j k * X * (K j k)ᴴ) ∧
    ∑ j, ∑ k, (K j k)ᴴ * K j k = 1 ∧
    ∀ j (ρ : Matrix (α × β) (α × β) ℂ), ρ ∈ AntisymEnt.pptStates α β →
      (AntisymEnt.ptransposeB (Λ j ρ)).PosSemidef

/-- A `[0, ∞]`-valued correlation measure on bipartite operators of every pair of finite local
dimensions (the type of the measures `E` of Table 3.2, p. 103). -/
abbrev BipartiteMeasure : Type 1 :=
  ∀ (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β],
    Matrix (α × β) (α × β) ℂ → ℝ≥0∞

/-- **PPT Mon** (Table 3.2, p. 103): for all PPT operations `ρ ↦ {p_j, ρ_j}` and every state `ρ`,
`E(ρ) ≥ Σ_j p_j E(ρ_j)`, with `p_j = Tr Λ_j(ρ)` and `ρ_j = Λ_j(ρ)/p_j` (an outcome with `p_j = 0`
contributes `0`). -/
def IsPPTMonotone (E : BipartiteMeasure) : Prop :=
  ∀ (α β α' β' J : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β'] [Fintype J]
    (Λ : J → Matrix (α × β) (α × β) ℂ → Matrix (α' × β') (α' × β') ℂ)
    (ρ : Matrix (α × β) (α × β) ℂ),
    IsPPTInstrument Λ → AntisymEnt.IsState ρ →
      ∑ j, ENNReal.ofReal ((Λ j ρ).trace.re) *
          E α' β' ((((Λ j ρ).trace.re)⁻¹ : ℂ) • Λ j ρ) ≤ E α β ρ

/-- The squashed entanglement `E_sq` (Definition 4.1, p. 131; published `AntisymEnt.squashedEnt`)
as a measure on all bipartite systems. -/
def squashedMeasure : BipartiteMeasure :=
  fun _ _ _ _ _ _ ρ => AntisymEnt.squashedEnt ρ

end BipartiteQS.KeyBound


