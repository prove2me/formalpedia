-- Prove2me | Definitions.hex_57.hex_ce.Def_AdlerVonStengel2026_Defs
-- name    : AdlerVonStengel2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-03T15:36:42.05415+00:00
-- url     : https://prove2.me/theorems/57ceb3c9-6d3b-57a4-a7d0-56c95673565a
-- title:
--   LP pairs, the Dantzig system, matrix games and the games K, E_M, F_M, G_M
-- statement:
--   Data $A\in\mathbb R^{m\times n}$, $b\in\mathbb R^m$, $c\in\mathbb R^n$; $(P)$: $\max c^\top x$, $Ax\le b$, $x\ge0$; $(D)$: $\min b^\top y$, $A^\top y\ge c$, $y\ge0$. $C=\begin{pmatrix}0&A\\-A^\top&0\end{pmatrix}$ and $d=(b,-c)$ on the index set $\mathrm{Fin}\,m\oplus\mathrm{Fin}\,n$; feasibility and optimality for $(P)$, $(D)$; the Dantzig system $Cz\le d$, $d^\top z\le0$, $z\ge0$; Farkas certificates $q\ge0$, $C^\top q\ge0$, $d^\top q<0$. Matrix games: mixed strategies, a column strategy guaranteeing $\delta$ ($Bp\le\delta\mathbf1$), a row strategy guaranteeing $\delta$ ($q^\top B\ge\delta\mathbf1^\top$), the value, and equilibrium strategies. The games $K$ (Dantzig), $E_M$ (Brooks-Reny), $F_M$ (von Stengel), $G_M$ (new, $\eta=1/(M+1)$) and $\widehat G_M$ of Remark 2; the Phase I programs $P_M$, $D_M$, $\widetilde P_M$ and their optima; the assumption on $M$ for $G_M$; and the Section 6 maps between strategies of $E_M$ and $F_M$.
-- source:
--   I. Adler, B. von Stengel, Simplified Equivalence of Linear Programming and Zero-Sum Games, arXiv:2612.00930v1 (2026), Sections 2 to 7

import Mathlib

/-!
# Linear programming and zero-sum games

Definitions for I. Adler and B. von Stengel, "Simplified Equivalence of Linear Programming and
Zero-Sum Games", arXiv:2612.00930v1 (2026), Sections 2 to 6.

Conventions.
* Data: `A : Matrix (Fin m) (Fin n) ℝ`, `b : Fin m → ℝ`, `c : Fin n → ℝ`. The primal is
  `max cᵀx, Ax ≤ b, x ≥ 0`; the dual is `min bᵀy, Aᵀy ≥ c, y ≥ 0`.
* The stacked index type is `Fin m ⊕ Fin n`; a stacked vector `z = (y, x)` has its dual block on
  `Sum.inl` and its primal block on `Sum.inr`.
* Vectors are functions; `≤` between vectors is componentwise.
* In a matrix game `B`, the column player pays `B i j` to the row player. The extra last row or
  column of a game is the index `none` of an `Option` type; `F_M` and `G_M` add two rows, indexed
  `some none` (the row of `d`) and `none` (the new last row).
-/

namespace AdlerVonStengel2026

open Matrix

variable {m n : ℕ}

/-- The stacked index type `(y, x)`. -/
abbrev Idx (m n : ℕ) := Fin m ⊕ Fin n

/-- The skew-symmetric block matrix `C = [[0, A], [-Aᵀ, 0]]`. -/
def Cmat (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Idx m n) (Idx m n) ℝ :=
  Matrix.fromBlocks 0 A (-Aᵀ) 0

/-- The stacked right-hand side `d = (b, -c)`. -/
def dvec (b : Fin m → ℝ) (c : Fin n → ℝ) : Idx m n → ℝ :=
  Sum.elim b (-c)

/-! ## Linear programs -/

/-- `x` is feasible for the primal `(P)`: `Ax ≤ b`, `x ≥ 0`. -/
def PFeas (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  A *ᵥ x ≤ b ∧ 0 ≤ x

/-- `y` is feasible for the dual `(D)`: `Aᵀy ≥ c`, `y ≥ 0`. -/
def DFeas (A : Matrix (Fin m) (Fin n) ℝ) (c : Fin n → ℝ) (y : Fin m → ℝ) : Prop :=
  c ≤ Aᵀ *ᵥ y ∧ 0 ≤ y

/-- `x` is an optimal solution of `(P)`. -/
def IsOptP (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (x : Fin n → ℝ) :
    Prop :=
  PFeas A b x ∧ ∀ x', PFeas A b x' → c ⬝ᵥ x' ≤ c ⬝ᵥ x

/-- `y` is an optimal solution of `(D)`. -/
def IsOptD (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (y : Fin m → ℝ) :
    Prop :=
  DFeas A c y ∧ ∀ y', DFeas A c y' → b ⬝ᵥ y ≤ b ⬝ᵥ y'

/-- Equation (1), the Dantzig system: `Cz ≤ d`, `dᵀz ≤ 0`, `z ≥ 0`. -/
def DantzigSol (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (z : Idx m n → ℝ) : Prop :=
  Cmat A *ᵥ z ≤ dvec b c ∧ dvec b c ⬝ᵥ z ≤ 0 ∧ 0 ≤ z

/-- Equation (2), a Farkas certificate: `q ≥ 0`, `Cᵀq ≥ 0`, `dᵀq < 0`. -/
def IsFarkas (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (q : Idx m n → ℝ) : Prop :=
  0 ≤ q ∧ 0 ≤ (Cmat A)ᵀ *ᵥ q ∧ dvec b c ⬝ᵥ q < 0

/-! ## Matrix games -/

/-- A mixed strategy: a probability vector. -/
def IsStrategy {κ : Type*} [Fintype κ] (p : κ → ℝ) : Prop :=
  0 ≤ p ∧ ∑ j, p j = 1

/-- The column strategy `p` guarantees the upper bound `δ`: `Bp ≤ δ𝟙`. -/
def ColGuarantees {ρ κ : Type*} [Fintype ρ] [Fintype κ] (B : Matrix ρ κ ℝ) (p : κ → ℝ)
    (δ : ℝ) : Prop :=
  IsStrategy p ∧ B *ᵥ p ≤ fun _ => δ

/-- The row strategy `q` guarantees the lower bound `δ`: `Bᵀq ≥ δ𝟙`. -/
def RowGuarantees {ρ κ : Type*} [Fintype ρ] [Fintype κ] (B : Matrix ρ κ ℝ) (q : ρ → ℝ)
    (δ : ℝ) : Prop :=
  IsStrategy q ∧ (fun _ => δ) ≤ q ᵥ* B

/-- `v` is the value of the game `B`: both players can guarantee `v`. -/
def IsValue {ρ κ : Type*} [Fintype ρ] [Fintype κ] (B : Matrix ρ κ ℝ) (v : ℝ) : Prop :=
  (∃ p, ColGuarantees B p v) ∧ ∃ q, RowGuarantees B q v

/-- A column equilibrium strategy: a column strategy that guarantees the value. -/
def IsColEq {ρ κ : Type*} [Fintype ρ] [Fintype κ] (B : Matrix ρ κ ℝ) (p : κ → ℝ) : Prop :=
  ∃ v, IsValue B v ∧ ColGuarantees B p v

/-- A row equilibrium strategy: a row strategy that guarantees the value. -/
def IsRowEq {ρ κ : Type*} [Fintype ρ] [Fintype κ] (B : Matrix ρ κ ℝ) (q : ρ → ℝ) : Prop :=
  ∃ v, IsValue B v ∧ RowGuarantees B q v

/-! ## The games -/

/-- Dantzig's skew-symmetric game `K = [[C, -d], [dᵀ, 0]]` (Section 5). -/
def Kmat (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) :
    Matrix (Option (Idx m n)) (Option (Idx m n)) ℝ :=
  fun i j => match i, j with
    | some i, some j => Cmat A i j
    | some i, none => -dvec b c i
    | none, some j => dvec b c j
    | none, none => 0

/-- The Brooks–Reny game `E_M = [[M C - d 𝟙ᵀ, -d], [M dᵀ, 0]]` (Section 3). -/
def Emat (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ) :
    Matrix (Option (Idx m n)) (Option (Idx m n)) ℝ :=
  fun i j => match i, j with
    | some i, some j => M * Cmat A i j - dvec b c i
    | some i, none => -dvec b c i
    | none, some j => M * dvec b c j
    | none, none => 0

/-- The von Stengel game `F_M = [[C, -d], [dᵀ, 0], [𝟙ᵀ, -M]]`, equation (3). -/
def Fmat (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ) :
    Matrix (Option (Option (Idx m n))) (Option (Idx m n)) ℝ :=
  fun i j => match i, j with
    | some i, j => Kmat A b c i j
    | none, some _ => 1
    | none, none => -M

/-- The new zero-value game `G_M = [[C, -d], [dᵀ, 0], [dᵀ + η𝟙ᵀ, -ηM]]` with `η = 1/(M+1)`,
equation (6). -/
noncomputable def Gmat (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ) :
    Matrix (Option (Option (Idx m n))) (Option (Idx m n)) ℝ :=
  fun i j => match i, j with
    | some i, j => Kmat A b c i j
    | none, some j => dvec b c j + 1 / (M + 1)
    | none, none => -(1 / (M + 1)) * M

/-- The extended game `Ĝ_M = [[K], [K - I + η 𝟙𝟙ᵀ]]` of Remark 2, with `η = 1/(M+1)`: the rows
`Sum.inl r` repeat `K`, and the rows `Sum.inr r` are `K - I + η 𝟙𝟙ᵀ`. -/
noncomputable def Ghat (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ) :
    Matrix (Option (Idx m n) ⊕ Option (Idx m n)) (Option (Idx m n)) ℝ :=
  fun i j => match i with
    | Sum.inl r => Kmat A b c r j
    | Sum.inr r => Kmat A b c r j - (if r = j then 1 else 0) + 1 / (M + 1)

/-! ## The bounded Phase I problems -/

/-- Feasibility for `P_M`: `Cz - 𝟙w ≤ d`, `dᵀz ≤ w`, `𝟙ᵀz ≤ M`, `z ≥ 0`. -/
def PMFeas (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (z : Idx m n → ℝ) (w : ℝ) : Prop :=
  Cmat A *ᵥ z - (fun _ => w) ≤ dvec b c ∧ dvec b c ⬝ᵥ z ≤ w ∧ ∑ i, z i ≤ M ∧ 0 ≤ z

/-- `(z, w)` is an optimum of `P_M` (minimizing `w`). -/
def IsPMOpt (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (z : Idx m n → ℝ) (w : ℝ) : Prop :=
  PMFeas A b c M z w ∧ ∀ z' w', PMFeas A b c M z' w' → w ≤ w'

/-- Feasibility for `D_M`: `Cᵀu + dλ + 𝟙ρ ≥ 0`, `𝟙ᵀu + λ = 1`, `u, λ, ρ ≥ 0`. -/
def DMFeas (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (u : Idx m n → ℝ) (lam rho : ℝ) : Prop :=
  0 ≤ (Cmat A)ᵀ *ᵥ u + lam • dvec b c + (fun _ => rho) ∧ ∑ i, u i + lam = 1 ∧
    0 ≤ u ∧ 0 ≤ lam ∧ 0 ≤ rho

/-- `(u, λ, ρ)` is an optimum of `D_M` (maximizing `-dᵀu - Mρ`). -/
def IsDMOpt (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (u : Idx m n → ℝ) (lam rho : ℝ) : Prop :=
  DMFeas A b c u lam rho ∧ ∀ u' lam' rho', DMFeas A b c u' lam' rho' →
    -(dvec b c ⬝ᵥ u') - M * rho' ≤ -(dvec b c ⬝ᵥ u) - M * rho

/-- Feasibility for the modified Phase I primal `P̃_M` (Section 4): `Cz - 𝟙w ≤ d`, `dᵀz ≤ w`,
`𝟙ᵀz - w ≤ M`, `z ≥ 0`. -/
def PMtFeas (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (z : Idx m n → ℝ) (w : ℝ) : Prop :=
  Cmat A *ᵥ z - (fun _ => w) ≤ dvec b c ∧ dvec b c ⬝ᵥ z ≤ w ∧ ∑ i, z i - w ≤ M ∧ 0 ≤ z

/-- `(z, w)` is an optimum of `P̃_M` (minimizing `w`). -/
def IsPMtOpt (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ)
    (z : Idx m n → ℝ) (w : ℝ) : Prop :=
  PMtFeas A b c M z w ∧ ∀ z' w', PMtFeas A b c M z' w' → w ≤ w'

/-- The "Assumption on `M` for `G_M`" (Section 5): a solution of the Dantzig system with
coordinate sum at most `M`, or a Farkas certificate `u` with `dᵀu = -1` and coordinate sum at
most `M`. -/
def GoodBound (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ) (M : ℝ) : Prop :=
  ((∃ z, DantzigSol A b c z) → ∃ z, DantzigSol A b c z ∧ ∑ i, z i ≤ M) ∧
    ((¬ ∃ z, DantzigSol A b c z) →
      ∃ u, IsFarkas A b c u ∧ dvec b c ⬝ᵥ u = -1 ∧ ∑ i, u i ≤ M)

/-! ## Section 6 maps -/

/-- Section 6 (i): the map from `E_M` column strategies `(h, σ)` to `F_M` (and `G_M`) column
strategies, `(h, σ) ↦ (M h, 1) / (1 + M 𝟙ᵀh)`. -/
noncomputable def mapEF (M : ℝ) (h : Option (Idx m n) → ℝ) : Option (Idx m n) → ℝ :=
  fun o => Option.elim o (1 / (1 + M * ∑ i, h (some i)))
    (fun i => M * h (some i) / (1 + M * ∑ i, h (some i)))

/-- Section 6 (i): the inverse map `(p, t) ↦ (p / (M t), 1 - 𝟙ᵀp / (M t))`. -/
noncomputable def mapFE (M : ℝ) (a : Option (Idx m n) → ℝ) : Option (Idx m n) → ℝ :=
  fun o => Option.elim o (1 - (∑ i, a (some i)) / (M * a none))
    (fun i => a (some i) / (M * a none))

end AdlerVonStengel2026


