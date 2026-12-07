-- Prove2me | Definitions.hex_13.hex_9f.Def_CityMoE
-- name    : CityMoE
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:06:43.75766+00:00
-- url     : https://prove2.me/theorems/139fe49e-2cae-5e44-8b12-7f856ef0b599
-- title:
--   Monogamy-of-entanglement game with BB84 states (Tomamichel–Fehr–Kaniewski–Wehner)
-- statement:
--   All spaces are finite-dimensional. For a finite set $X$ write $\mathbb{C}^X$ for the Hilbert space with orthonormal basis $\{|x\rangle\}_{x\in X}$; operators on $\mathbb{C}^X$ are $X\times X$ complex matrices, and $\mathbb{C}^{X\times Y}=\mathbb{C}^X\otimes\mathbb{C}^Y$.
--
--   - An operator $E$ is an **effect** if $0\le E\le 1$; a **projector** if $P=P^\dagger=P^2$; a **state** if $\rho\ge 0$ and $\operatorname{tr}\rho=1$.
--   - A family $\{M_o\}_{o\in O}$ is a **POVM** if $M_o\ge 0$ for all $o$ and $\sum_o M_o=1$; it is a **projective measurement** (PVM) if every $M_o$ is a projector and $\sum_o M_o=1$.
--   - **BB84 states.** Alice's register is $n$ qubits, $\mathbb{C}^{\{0,1\}^n}$. For $\theta,x\in\{0,1\}^n$,
--
--     $$|x^\theta\rangle := \bigotimes_{i=1}^n H^{\theta_i}|x_i\rangle,\qquad A^\theta_x := |x^\theta\rangle\langle x^\theta| ,$$
--
--     where $H$ is the Hadamard matrix; explicitly $\langle y|H^{0}|x\rangle=[x=y]$ and $\langle y|H^{1}|x\rangle=(-1)^{xy}/\sqrt2$.
--   - **Winning operator.** For $\theta\in\{0,1\}^n$ and families $\{P_x\}_{x}$ on $\mathbb{C}^B$, $\{Q_x\}_{x}$ on $\mathbb{C}^C$ indexed by $x\in\{0,1\}^n$,
--
--     $$\Pi^\theta(P,Q) := \sum_{x\in\{0,1\}^n} A^\theta_x\otimes P_x\otimes Q_x .$$
--
--   - **Strategy.** A strategy $S$ for the $n$-round game consists of finite sets $B$, $C$, an operator $\rho$ on $\mathbb{C}^{\{0,1\}^n}\otimes\mathbb{C}^B\otimes\mathbb{C}^C$, and for each $\theta\in\{0,1\}^n$ families $\{B^\theta_x\}_x$ on $\mathbb{C}^B$ and $\{C^\theta_x\}_x$ on $\mathbb{C}^C$. It is **valid** if $\rho$ is a state and every $\{B^\theta_x\}_x$ and $\{C^\theta_x\}_x$ is a POVM.
--   - **Winning probability.** Alice measures her qubits in the BB84 basis $\theta$ chosen uniformly at random, obtaining $x$, and announces $\theta$; Bob and Charlie measure $\{B^\theta_x\}_x$ and $\{C^\theta_x\}_x$ and win iff both outcomes equal $x$:
--
--     $$p_{\mathrm{win}}(S) := \frac1{2^n}\sum_{\theta\in\{0,1\}^n}\operatorname{tr}\!\big(\Pi^\theta(B^\theta,C^\theta)\,\rho\big).$$
-- source:
--   Tomamichel–Fehr–Kaniewski–Wehner, A monogamy-of-entanglement game with applications to device-independent quantum cryptography, New J. Phys. 15 (2013), https://arxiv.org/abs/1210.4359, Definitions 1–3

import Mathlib

/-!
# The monogamy-of-entanglement game

Finite-dimensional model. Every register is a finite type `X`; a vector is a function
`X → ℂ`, an operator is a `Matrix X X ℂ`. A tuple of registers is the product type, so
`A × B × C` is the tensor product `A ⊗ B ⊗ C`.

The `n`-round BB84 monogamy-of-entanglement game (Tomamichel–Fehr–Kaniewski–Wehner,
New J. Phys. 15 (2013) 103002, arXiv:1210.4359):

* Alice's register is `Reg n = Fin n → Bool` (`n` qubits; `false = 0`, `true = 1`).
* For a basis string `θ` and an outcome string `x`, `bb84 θ x = ⊗ᵢ H^{θᵢ}|xᵢ⟩` and
  `A θ x = |bb84 θ x⟩⟨bb84 θ x|`.
* A **strategy** consists of finite registers `B` (Bob) and `C` (Charlie), a density matrix `ρ`
  on `Reg n ⊗ B ⊗ C`, and for every `θ` a POVM `Bm θ` on `B` and a POVM `Cm θ` on `C`, both
  with outcomes in `Reg n`.
* Alice measures her register in the uniformly random basis `θ`, obtaining `x`, and announces
  `θ`; Bob and Charlie, who cannot communicate, measure `Bm θ` and `Cm θ` and win iff both
  outcomes equal `x`. The winning operator for `θ` is `winOp θ (Bm θ) (Cm θ) =
  ∑ₓ A θ x ⊗ Bm θ x ⊗ Cm θ x` and the winning probability is
  `winProb = 2^{-n} ∑_θ tr(winOp θ (Bm θ) (Cm θ) · ρ)`.

Operator inequalities are stated in the Loewner order: `‖M‖ ≤ c` is written as
`c² • 1 − Mᴴ M` being positive semidefinite.
-/

namespace CityMoE

open scoped BigOperators Matrix ComplexOrder

/-- An effect: `0 ≤ E ≤ 1`. -/
def IsEffect {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℂ) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- An orthogonal projector. -/
def IsProjector {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

/-- A density matrix: positive semidefinite with trace `1`. -/
def IsState {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A POVM with outcomes in `O`. -/
def IsPOVM {ι O : Type*} [Fintype ι] [DecidableEq ι] [Fintype O] (M : O → Matrix ι ι ℂ) :
    Prop :=
  (∀ o, (M o).PosSemidef) ∧ ∑ o, M o = 1

/-- A projective measurement with outcomes in `O`: orthogonal projectors summing to `1`. -/
def IsPVM {ι O : Type*} [Fintype ι] [DecidableEq ι] [Fintype O] (M : O → Matrix ι ι ℂ) :
    Prop :=
  (∀ o, IsProjector (M o)) ∧ ∑ o, M o = 1

/-! ## BB84 states -/

/-- Alice's register: `n` qubits. Also the type of basis strings and of outcome strings. -/
abbrev Reg (n : ℕ) := Fin n → Bool

/-- The amplitude `⟨y|H^t|x⟩` of a single-qubit BB84 state (`t = false`: computational basis,
`t = true`: Hadamard basis). -/
noncomputable def bb84Amp (t x y : Bool) : ℂ :=
  if t then (if x && y then -1 else 1) / (Real.sqrt 2 : ℂ) else if x = y then 1 else 0

/-- The BB84 state `⊗ᵢ H^{θᵢ}|xᵢ⟩`. -/
noncomputable def bb84 {n : ℕ} (θ x : Reg n) : Reg n → ℂ :=
  fun y => ∏ i, bb84Amp (θ i) (x i) (y i)

/-- Alice's rank-one projector `|bb84 θ x⟩⟨bb84 θ x|`. -/
noncomputable def A {n : ℕ} (θ x : Reg n) : Matrix (Reg n) (Reg n) ℂ :=
  fun y y' => bb84 θ x y * star (bb84 θ x y')

/-! ## The game -/

/-- The tensor product `L ⊗ M ⊗ N` of three operators. -/
def tens3 {X B C : Type*} (L : Matrix X X ℂ) (M : Matrix B B ℂ) (N : Matrix C C ℂ) :
    Matrix (X × B × C) (X × B × C) ℂ :=
  fun p q => L p.1 q.1 * M p.2.1 q.2.1 * N p.2.2 q.2.2

/-- The winning operator for basis `θ` when Bob measures `PB` and Charlie measures `PC`:
`∑ₓ A θ x ⊗ PB x ⊗ PC x`. -/
noncomputable def winOp {n : ℕ} {B C : Type*} (θ : Reg n) (PB : Reg n → Matrix B B ℂ)
    (PC : Reg n → Matrix C C ℂ) : Matrix (Reg n × B × C) (Reg n × B × C) ℂ :=
  ∑ x, tens3 (A θ x) (PB x) (PC x)

/-- A strategy for the `n`-round game: registers `B` and `C`, a shared state `ρ` on
`Reg n ⊗ B ⊗ C`, and for every basis string `θ` the measurements `Bm θ` on `B` and `Cm θ` on
`C` (outcome `x ↦ Bm θ x`, `x ↦ Cm θ x`). -/
structure Strategy (n : ℕ) where
  B : Type
  C : Type
  [fintypeB : Fintype B]
  [decEqB : DecidableEq B]
  [fintypeC : Fintype C]
  [decEqC : DecidableEq C]
  ρ : Matrix (Reg n × B × C) (Reg n × B × C) ℂ
  Bm : Reg n → Reg n → Matrix B B ℂ
  Cm : Reg n → Reg n → Matrix C C ℂ

attribute [instance] Strategy.fintypeB Strategy.decEqB Strategy.fintypeC Strategy.decEqC

/-- `ρ` is a density matrix and every `Bm θ`, `Cm θ` is a POVM. -/
def Strategy.IsValid {n : ℕ} (S : Strategy n) : Prop :=
  IsState S.ρ ∧ (∀ θ, IsPOVM (S.Bm θ)) ∧ ∀ θ, IsPOVM (S.Cm θ)

/-- Winning probability `2^{-n} ∑_θ tr(winOp θ (Bm θ) (Cm θ) · ρ)`. -/
noncomputable def Strategy.winProb {n : ℕ} (S : Strategy n) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ θ : Reg n, ((winOp θ (S.Bm θ) (S.Cm θ) * S.ρ).trace).re

end CityMoE


