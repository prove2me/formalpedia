-- Prove2me | Definitions.hex_18.hex_78.Def_CoupledMinMaxHardness_QuasiVI
-- name    : CoupledMinMaxHardness_QuasiVI
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:08:21.283386+00:00
-- url     : https://prove2.me/theorems/18782ca0-c23f-54b0-82c2-6affc8540f6b
-- title:
--   Problems 8-9 — QuasiVI and Kakutani data, relaxed correspondence Q^ν, promises, monotone operators, linear constraints
-- statement:
--   QuasiVI/Kakutani data (Problems 8-9, p. 13) are an operator $F:\mathbb R^d\to\mathbb R^d$, a matrix function $A:[0,1]^d\to\mathbb R^{n\times d}$ and a vector function $b:[0,1]^d\to\mathbb R^n$. The correspondence is $Q^\nu(\tilde z)=\{z\in[0,1]^d:A(\tilde z)z\le b(\tilde z)+\nu\mathbf 1\}$ with $\mathbf 1\in\mathbb R^n$; $Q=Q^0$.
--
--   * A **QuasiVI solution** is $z\in Q^\nu(z)$ with $F(z)^\top(\tilde z-z)\ge-\epsilon$ for all $\tilde z\in Q^\nu(z)$; a **Kakutani solution** is $z\in Q^\nu(z)$.
--   * Promise of Problem 8: $F$ is $G$-Lipschitz on $\mathbb R^d$; $A$ is $L$-Lipschitz in the sense of footnote 6 ($\tilde z\mapsto A(\tilde z)z$ is $L$-Lipschitz on the cube for every $z\in[0,1]^d$); $b$ is $L$-Lipschitz on the cube; $Q(z)\neq\emptyset$ for every $z\in[0,1]^d$. Problem 9 has the same promise without $F$.
--   * $F$ is **monotone** if $(F(z)-F(z'))^\top(z-z')\ge0$ for all $z,z'\in\mathbb R^d$ (p. 13); the constraints are **linear** if on the cube $A(\cdot)$ is constant and $b(\cdot)$ is affine.
--
--   **Formalization Note.** Problem 8 prints $b:\mathbb R^n\to\mathbb R^d$ and $\nu\mathbf 1_d$, which is ill-typed beside $A(\tilde z)z\in\mathbb R^n$; here $b:[0,1]^d\to\mathbb R^n$ and $\mathbf 1\in\mathbb R^n$, as in the proofs of Proposition B.2 (p. 34) and Lemma D.4 (p. 36).
-- source:
--   arXiv:2411.03248v3, Problems 8 and 9 and footnote 6, p. 13

import Mathlib
import Definitions.hex_1b.hex_c3.Def_CoupledMinMaxHardness_Geometry

set_option autoImplicit false

open scoped Matrix

namespace CoupledMinMaxHardness

/-! Quasi-variational inequalities over relaxed polyhedral correspondences (Bernasconi, Castiglioni,
Celli and Farina, arXiv:2411.03248v3, Section 2.2, Problems 8 and 9, p. 13). -/

/-- The data of a QuasiVI or Kakutani instance: an operator `F : ℝ^d → ℝ^d`, a matrix-valued
function `A : [0,1]^d → ℝ^{n×d}` and a vector-valued function `b : [0,1]^d → ℝ^n`. -/
structure QVIFun (d n : ℕ) where
  F : (Fin d → ℝ) → Fin d → ℝ
  A : (Fin d → ℝ) → Matrix (Fin n) (Fin d) ℝ
  b : (Fin d → ℝ) → Fin n → ℝ

/-- The relaxed correspondence `Q^ν(z̃) = {z ∈ [0,1]^d : A(z̃) z ≤ b(z̃) + ν 1}` (p. 13), with the
all-ones vector of `ℝ^n`; `Q(z̃)` is `Q 0 z̃`. -/
def QVIFun.Q {d n : ℕ} (P : QVIFun d n) (ν : ℝ) (zt : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {z | z ∈ cube d ∧ ∀ i, (P.A zt *ᵥ z) i ≤ P.b zt i + ν}

/-- A **solution of QuasiVI** (Problem 8, p. 13): `z ∈ Q^ν(z)` with `F(z)ᵀ(z̃ − z) ≥ −ϵ` for all
`z̃ ∈ Q^ν(z)`. -/
def QVIFun.IsSol {d n : ℕ} (P : QVIFun d n) (ε ν : ℝ) (z : Fin d → ℝ) : Prop :=
  z ∈ P.Q ν z ∧ ∀ zt ∈ P.Q ν z, dot (P.F z) (zt - z) ≥ -ε

/-- A **solution of Kakutani** (Problem 9, p. 13): a point `z` with `z ∈ Q^ν(z)`. -/
def QVIFun.IsFixed {d n : ℕ} (P : QVIFun d n) (ν : ℝ) (z : Fin d → ℝ) : Prop :=
  z ∈ P.Q ν z

/-- `F : ℝ^d → ℝ^d` is `G`-Lipschitz (Problem 8, p. 13). -/
def QVIFun.OpLipschitz {d n : ℕ} (P : QVIFun d n) (G : ℝ) : Prop :=
  ∀ z z' : Fin d → ℝ, nrm (P.F z - P.F z') ≤ G * nrm (z - z')

/-- `A` is `L`-Lipschitz in the sense of footnote 6, p. 13: for every `z ∈ [0,1]^d`, the map
`z̃ ↦ A(z̃) z` is `L`-Lipschitz on `[0,1]^d`. -/
def QVIFun.ALipschitz {d n : ℕ} (P : QVIFun d n) (L : ℝ) : Prop :=
  ∀ z ∈ cube d, ∀ z1 ∈ cube d, ∀ z2 ∈ cube d, nrm (P.A z1 *ᵥ z - P.A z2 *ᵥ z) ≤ L * nrm (z1 - z2)

/-- `b : [0,1]^d → ℝ^n` is `L`-Lipschitz. -/
def QVIFun.bLipschitz {d n : ℕ} (P : QVIFun d n) (L : ℝ) : Prop :=
  ∀ z1 ∈ cube d, ∀ z2 ∈ cube d, nrm (P.b z1 - P.b z2) ≤ L * nrm (z1 - z2)

/-- The nonemptiness promise of Problems 8 and 9 (p. 13): `Q(z) ≠ ∅` for all `z ∈ [0,1]^d`. -/
def QVIFun.QNonempty {d n : ℕ} (P : QVIFun d n) : Prop :=
  ∀ z ∈ cube d, (P.Q 0 z).Nonempty

/-- The promise of Problem 8: `F` is `G`-Lipschitz, `A` and `b` are `L`-Lipschitz, and `Q(z) ≠ ∅`
for all `z ∈ [0,1]^d`. -/
def QVIFun.Promise {d n : ℕ} (P : QVIFun d n) (G L : ℝ) : Prop :=
  P.OpLipschitz G ∧ P.ALipschitz L ∧ P.bLipschitz L ∧ P.QNonempty

/-- The promise of Problem 9 (Kakutani): `A` and `b` are `L`-Lipschitz and `Q(z) ≠ ∅` for all
`z ∈ [0,1]^d`. -/
def QVIFun.KakutaniPromise {d n : ℕ} (P : QVIFun d n) (L : ℝ) : Prop :=
  P.ALipschitz L ∧ P.bLipschitz L ∧ P.QNonempty

/-- `F` is **monotone** (p. 13): `(F(z) − F(z′))ᵀ(z − z′) ≥ 0` for all `z, z′ ∈ ℝ^d`. -/
def QVIFun.Monotone {d n : ℕ} (P : QVIFun d n) : Prop :=
  ∀ z z' : Fin d → ℝ, 0 ≤ dot (P.F z - P.F z') (z - z')

/-- The constraints are **linear** (Corollary 3.3, p. 14): `A(z̃) z ≤ b(z̃)` is linear in `(z, z̃)`,
i.e. on `[0,1]^d` the matrix `A(·)` is constant and `b(·)` is affine. -/
def QVIFun.LinearConstraints {d n : ℕ} (P : QVIFun d n) : Prop :=
  ∃ (A0 : Matrix (Fin n) (Fin d) ℝ) (B : Matrix (Fin n) (Fin d) ℝ) (c : Fin n → ℝ),
    ∀ z ∈ cube d, P.A z = A0 ∧ P.b z = B *ᵥ z + c

end CoupledMinMaxHardness


