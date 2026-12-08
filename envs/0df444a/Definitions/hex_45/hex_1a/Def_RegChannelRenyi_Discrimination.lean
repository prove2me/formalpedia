-- Prove2me | Definitions.hex_45.hex_1a.Def_RegChannelRenyi_Discrimination
-- name    : RegChannelRenyi_Discrimination
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:17.037463+00:00
-- url     : https://prove2.me/theorems/451a068f-9373-5b9f-9c78-31ec66fe035b
-- title:
--   Parallel and adaptive channel discrimination strategies, their errors α_n, β_n and the optimal type-II error β^ε_{n,x} (138)
-- statement:
--   A **parallel** $n$-use strategy prepares a state $\rho$ on $R\otimes A^{\otimes n}$ ($R$ finite of any dimension), applies $E^{\otimes n}$ or $F^{\otimes n}$ and measures a binary POVM $\{P,1-P\}$ on $R\otimes B^{\otimes n}$. An **adaptive** $n$-use strategy prepares a state on $R_0\otimes A$; after the $i$-th channel use ($i<n-1$, uses indexed from $0$) it applies an arbitrary CPTP map $R_i\otimes B\to R_{i+1}\otimes A$ (finite memories of arbitrary dimensions), and after the last use it measures $\{P,1-P\}$ on $R_{n-1}\otimes B$. The same strategy is run under both hypotheses; $P$ decides $E$. With $\rho_n,\sigma_n$ the final states under $E,F$: $\alpha_n(T,E)=\operatorname{tr}[(1-P)\rho_n]$, $\beta_n(T,F)=\operatorname{tr}[P\sigma_n]$, and $\beta^\varepsilon_{n,x}(E\|F)=\inf_{T\in\mathcal T_{n,x}}\{\beta_n(T,F):\alpha_n(T,E)\le\varepsilon\}$ (138), $x\in\{\text{parallel},\text{adaptive}\}$, valued in $[0,\infty]$. The rate $-\frac1n\log\beta$ is valued in $[-\infty,+\infty]$ with $-\log0=+\infty$.
-- source:
--   Schmitt and Sutter, arXiv:2609.29885v1, Section 4.2, Equation (138), p. 15

import Mathlib
import Definitions.hex_4d.hex_5f.Def_RegChannelRenyi_ChannelDiv

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap

noncomputable section

open Classical

/-!
Channel discrimination strategies (Schmitt–Sutter, arXiv:2609.29885v1, Section 4.2, Equation
(138), p. 15). The paper uses the standard strategy classes of its reference [45]:

* a **parallel** `n`-use strategy prepares one state `ρ` on `R ⊗ A^{⊗n}` (finite reference `R`
  of unrestricted dimension), applies `E^{⊗n}` (resp. `F^{⊗n}`) and measures a binary POVM
  `{P, 1 − P}` on `R ⊗ B^{⊗n}`;
* an **adaptive** `n`-use strategy prepares a state on `R_1 ⊗ A`, and after the `i`-th channel use
  (`i < n`) applies an arbitrary CPTP map `R_i ⊗ B → R_{i+1} ⊗ A` (finite memories of arbitrary
  dimension), then measures a binary POVM on `R_n ⊗ B` after the `n`-th use.

The same preparation, interleaving maps and test are used under both hypotheses. `P` decides for
`E`; `α_n(T,E) = tr[(1 − P) ρ_n]`, `β_n(T,F) = tr[P σ_n]`;
`β^ε_{n,x}(E‖F) = inf_{T ∈ T_{n,x}} {β_n(T,F) : α_n(T,E) ≤ ε}` (138), valued in `[0, ∞]` so that
`−(1/n) log β` is `+∞` when `β = 0`. Uses are indexed `0, …, n−1`; memory `i` is
`ℂ^{dim i + 1}`.
-/

namespace RegChannelRenyi

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A binary test `0 ≤ P ≤ 1`. -/
def IsTest {d : Type} [Fintype d] [DecidableEq d] (P : Matrix d d ℂ) : Prop :=
  P.PosSemidef ∧ (1 - P).PosSemidef

/-- A parallel `n`-use discrimination strategy for channels `A → B`. -/
structure ParallelStrategy (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℕ) where
  /-- the reference is `ℂ^{dim + 1}` -/
  dim : ℕ
  /-- the input state on `R ⊗ A^{⊗n}` -/
  input : Matrix (Fin (dim + 1) × (Fin n → a)) (Fin (dim + 1) × (Fin n → a)) ℂ
  /-- the test operator `P` (deciding `E`) on `R ⊗ B^{⊗n}` -/
  test : Matrix (Fin (dim + 1) × (Fin n → b)) (Fin (dim + 1) × (Fin n → b)) ℂ
  input_density : IsDensity input
  test_isTest : IsTest test

/-- Final state of a parallel strategy when the unknown channel is `G`. -/
def ParallelStrategy.output {n : ℕ} (S : ParallelStrategy a b n) (G : MatrixMap a b ℂ) :
    Matrix (Fin (S.dim + 1) × (Fin n → b)) (Fin (S.dim + 1) × (Fin n → b)) ℂ :=
  idTensor (Fin (S.dim + 1)) (tensorPow G n) S.input

/-- An adaptive `n`-use discrimination strategy for channels `A → B`. -/
structure AdaptiveStrategy (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (n : ℕ) where
  /-- memory `R_i` before the `i`-th use is `ℂ^{dim i + 1}` -/
  dim : ℕ → ℕ
  /-- initial state on `R_0 ⊗ A` -/
  init : Matrix (Fin (dim 0 + 1) × a) (Fin (dim 0 + 1) × a) ℂ
  /-- interleaving map after the `i`-th use, `R_i ⊗ B → R_{i+1} ⊗ A` -/
  maps : ∀ i : ℕ, MatrixMap (Fin (dim i + 1) × b) (Fin (dim (i + 1) + 1) × a) ℂ
  /-- final test operator `P` (deciding `E`) on `R_{n−1} ⊗ B` -/
  test : Matrix (Fin (dim (n - 1) + 1) × b) (Fin (dim (n - 1) + 1) × b) ℂ
  init_density : IsDensity init
  maps_cptp : ∀ i, i + 1 < n → IsCPTP (maps i)
  test_isTest : IsTest test

/-- The state on `R_i ⊗ B` right after the `i`-th use of the unknown channel `G`. -/
def AdaptiveStrategy.stateAfter {n : ℕ} (S : AdaptiveStrategy a b n) (G : MatrixMap a b ℂ) :
    (i : ℕ) → Matrix (Fin (S.dim i + 1) × b) (Fin (S.dim i + 1) × b) ℂ
  | 0 => idTensor (Fin (S.dim 0 + 1)) G S.init
  | i + 1 => idTensor (Fin (S.dim (i + 1) + 1)) G (S.maps i (S.stateAfter G i))

/-- Type-I error `α_n(T,E) = tr[(1 − P) ρ_n]` of a parallel strategy. -/
def ParallelStrategy.errI {n : ℕ} (S : ParallelStrategy a b n) (E : MatrixMap a b ℂ) : ℝ :=
  ((1 - S.test) * S.output E).trace.re

/-- Type-II error `β_n(T,F) = tr[P σ_n]` of a parallel strategy. -/
def ParallelStrategy.errII {n : ℕ} (S : ParallelStrategy a b n) (F : MatrixMap a b ℂ) : ℝ :=
  (S.test * S.output F).trace.re

/-- Type-I error `α_n(T,E) = tr[(1 − P) ρ_n]` of an adaptive strategy (`n ≥ 1` uses). -/
def AdaptiveStrategy.errI {n : ℕ} (S : AdaptiveStrategy a b n) (E : MatrixMap a b ℂ) : ℝ :=
  ((1 - S.test) * S.stateAfter E (n - 1)).trace.re

/-- Type-II error `β_n(T,F) = tr[P σ_n]` of an adaptive strategy (`n ≥ 1` uses). -/
def AdaptiveStrategy.errII {n : ℕ} (S : AdaptiveStrategy a b n) (F : MatrixMap a b ℂ) : ℝ :=
  (S.test * S.stateAfter F (n - 1)).trace.re

/-- `β^ε_{n,parallel}(E‖F)`, Equation (138), in `[0, ∞]`. -/
def betaParallel (ε : ℝ) (n : ℕ) (E F : MatrixMap a b ℂ) : ENNReal :=
  ⨅ (S : ParallelStrategy a b n) (_ : S.errI E ≤ ε), ENNReal.ofReal (S.errII F)

/-- `β^ε_{n,adaptive}(E‖F)`, Equation (138), in `[0, ∞]`. -/
def betaAdaptive (ε : ℝ) (n : ℕ) (E F : MatrixMap a b ℂ) : ENNReal :=
  ⨅ (S : AdaptiveStrategy a b n) (_ : S.errI E ≤ ε), ENNReal.ofReal (S.errII F)

/-- The rate `−(1/n) log β` in `EReal` (`−log 0 = +∞`). -/
def rate (n : ℕ) (β : ENNReal) : EReal :=
  (((1 : ℝ) / n : ℝ) : EReal) * -(ENNReal.log β)

end RegChannelRenyi


