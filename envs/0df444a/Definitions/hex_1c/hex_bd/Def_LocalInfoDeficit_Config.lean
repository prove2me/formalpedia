-- Prove2me | Definitions.hex_1c.hex_bd.Def_LocalInfoDeficit_Config
-- name    : LocalInfoDeficit_Config
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:46.059695+00:00
-- url     : https://prove2.me/theorems/1cbd730f-66e0-5d83-9ee4-b7fc1d1fd6bd
-- title:
--   Configurations, reduced states, information $I(\rho)=\log_2 D-S(\rho)$ and local information
-- statement:
--   A **configuration** consists of a finite set $P$ of parties, a finite set $J$ of elementary subsystems with dimensions $d_j$, and an allocation $\mathrm{own}:J\to P$ (party $\mathrm{own}(j)$ holds subsystem $j$). The total space is $\mathcal H=\bigotimes_{j\in J}\mathbb C^{d_j}$, of dimension $D=\prod_j d_j$; party $X$'s space is $\mathcal H_X=\bigotimes_{\mathrm{own}(j)=X}\mathbb C^{d_j}$.
--
--   - $V\otimes 1$ denotes an operator $V$ on a set $T$ of subsystems extended by the identity on the others; $\operatorname{tr}_{\bar T}\rho$ is the partial trace onto $T$.
--   - The **reduced state** of party $X$ is $\rho_X=\operatorname{tr}_{\overline{\{j:\mathrm{own}(j)=X\}}}\rho$. A party holding nothing has a $1\times1$ reduced state, so its entropy and information are $0$ (the paper's null-subsystem convention, p. 8).
--   - For operators $\tau_X$ on the parties' spaces, $\bigotimes_X\tau_X$ is their tensor product.
--   - The **information** of a state is $I(\rho)=\log_2D-S(\rho)$ (eq. (1)), $S(\rho)=-\operatorname{tr}\rho\log_2\rho$.
--   - The **local information** is $\sum_X I(\rho_X)=\sum_X(\log_2\dim\mathcal H_X-S(\rho_X))$, the quantity maximized in Definition 3.
--   - $|\psi\rangle\langle\psi|$ is the pure state of a vector $\psi$.
--
--   **Formalization Note** The computational basis of $\mathcal H$ is indexed by `Sp d = ∀ j, Fin (d j)`, so operators are `Matrix (Sp d) (Sp d) ℂ`. $S$ is the published base-2 `QAlgorithms.vnEntropy`. The paper works with qubits ($d_j=2$) and two parties; a configuration allows any finite number of parties and subsystems of any dimension, which Section VI E and the qudit examples use.
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, eq. (1), p. 4; Section III, pp. 6-7; Definition 3, p. 8

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble

open Matrix

namespace LocalInfoDeficit

/-!
# Configurations, reduced states and the information function

M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak,
*Local versus non-local information in quantum information theory: formalism and phenomena*,
arXiv:quant-ph/0410090v1, eq. (1) (p. 4), Section III (pp. 6-7) and Definition 3 (p. 8).

A **configuration** is a finite type `P` of parties, a finite type `J` of elementary subsystems
with dimensions `d : J → ℕ`, and an allocation `own : J → P` (party `own j` holds subsystem `j`).
The total space is `H = ⊗_j ℂ^{d j}`; its computational basis is indexed by `Sp d = ∀ j, Fin (d j)`,
so an operator on `H` is a `Matrix (Sp d) (Sp d) ℂ`. For a finite set `T` of subsystems,
`Sub d T = ∀ j ∈ T, Fin (d j)` indexes the basis of `⊗_{j∈T} ℂ^{d j}` and `Cmp d T` that of the
complement; `res T x` and `cres T x` split a basis string `x`.

* `embedOn T V` is `V ⊗ 1`: the operator `V` on the subsystems `T`, identity on the others.
* `ptraceOnto T ρ` is the partial trace of `ρ` onto the subsystems `T`.
* `owned own X` is the set of subsystems held by party `X`, `Loc own X` its basis index type and
  `redState own X ρ = ρ_X` the reduced state of party `X`. A party that holds nothing has a
  `1 × 1` reduced state (`Loc` is a one-point type), so its entropy and information are `0`: the
  paper's null-subsystem convention (p. 8) holds automatically.
* `tensorLocal own τ = ⊗_X τ_X` for a family of operators `τ_X` on the parties' spaces.
* `information ρ = log₂ D − S(ρ)` (eq. (1)), `D = dim H`, and
  `localInfo own ρ = Σ_X (log₂ dim H_X − S(ρ_X))`, the local information `Σ_X I(ρ_X)` of
  Definition 3 (eq. (8)).

Entropies are the published base-2 von Neumann entropy `QAlgorithms.vnEntropy`.
-/

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Basis strings of the total space `⊗_j ℂ^{d j}`. -/
abbrev Sp (d : J → ℕ) : Type := ∀ j : J, Fin (d j)

/-- Basis strings of the subsystems in `T`. -/
abbrev Sub (d : J → ℕ) (T : Finset J) : Type := ∀ j : {j : J // j ∈ T}, Fin (d j.1)

/-- Basis strings of the subsystems outside `T`. -/
abbrev Cmp (d : J → ℕ) (T : Finset J) : Type := ∀ j : {j : J // j ∉ T}, Fin (d j.1)

/-- The restriction of a basis string to the subsystems in `T`. -/
def res {d : J → ℕ} (T : Finset J) (x : Sp d) : Sub d T := fun j => x j.1

/-- The restriction of a basis string to the subsystems outside `T`. -/
def cres {d : J → ℕ} (T : Finset J) (x : Sp d) : Cmp d T := fun j => x j.1

/-- `V ⊗ 1`: the operator `V` on the subsystems `T` and the identity on the other subsystems. -/
def embedOn {d : J → ℕ} (T : Finset J) (V : Matrix (Sub d T) (Sub d T) ℂ) :
    Matrix (Sp d) (Sp d) ℂ :=
  Matrix.of fun x y => if cres T x = cres T y then V (res T x) (res T y) else 0

/-- The partial trace of `ρ` onto the subsystems `T` (the subsystems outside `T` traced out):
`(ρ_T)_{a b} = Σ_c ρ_{(a,c),(b,c)}`. -/
def ptraceOnto {d : J → ℕ} (T : Finset J) (ρ : Matrix (Sp d) (Sp d) ℂ) :
    Matrix (Sub d T) (Sub d T) ℂ :=
  Matrix.of fun a b => ∑ x : Sp d, ∑ y : Sp d,
    if res T x = a ∧ res T y = b ∧ cres T x = cres T y then ρ x y else 0

variable {P : Type} [Fintype P] [DecidableEq P]

/-- The subsystems held by party `X` under the allocation `own`. -/
def owned (own : J → P) (X : P) : Finset J := Finset.univ.filter fun j => own j = X

/-- Basis strings of party `X`'s space `⊗_{own j = X} ℂ^{d j}`. -/
abbrev Loc (d : J → ℕ) (own : J → P) (X : P) : Type := Sub d (owned own X)

/-- The reduced state `ρ_X` of party `X` under the allocation `own`. -/
def redState {d : J → ℕ} (own : J → P) (X : P) (ρ : Matrix (Sp d) (Sp d) ℂ) :
    Matrix (Loc d own X) (Loc d own X) ℂ :=
  ptraceOnto (owned own X) ρ

/-- `⊗_X τ_X`: the tensor product over the parties of operators `τ_X` on their spaces,
`(⊗_X τ_X)_{x y} = Π_X (τ_X)_{x_X y_X}`. -/
def tensorLocal {d : J → ℕ} (own : J → P) (τ : (X : P) → Matrix (Loc d own X) (Loc d own X) ℂ) :
    Matrix (Sp d) (Sp d) ℂ :=
  Matrix.of fun x y => ∏ X : P, τ X (res (owned own X) x) (res (owned own X) y)

/-- The information function `I(ρ) = log₂ D − S(ρ)` (eq. (1), p. 4), `D` the dimension of the
total space, `S` the base-2 von Neumann entropy. -/
noncomputable def information {d : J → ℕ} (ρ : Matrix (Sp d) (Sp d) ℂ) : ℝ :=
  Real.logb 2 (Fintype.card (Sp d)) - QAlgorithms.vnEntropy ρ

/-- The local information `Σ_X I(ρ_X) = Σ_X (log₂ dim H_X − S(ρ_X))` under the allocation `own`
(the objective of eq. (8), p. 8); a party holding nothing contributes `0`. -/
noncomputable def localInfo {d : J → ℕ} (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) : ℝ :=
  ∑ X : P, (Real.logb 2 (Fintype.card (Loc d own X)) - QAlgorithms.vnEntropy (redState own X ρ))

/-- The pure state `|ψ⟩⟨ψ|` of a vector `ψ`. -/
def pureDens {ι : Type} (ψ : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec ψ (star ψ)

end LocalInfoDeficit


