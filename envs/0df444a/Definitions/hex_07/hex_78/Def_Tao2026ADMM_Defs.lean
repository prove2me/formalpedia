-- Prove2me | Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
-- name    : Tao2026ADMM_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T20:25:35.051871+00:00
-- url     : https://prove2.me/theorems/077880ca-76a2-5af4-9807-72406877b149
-- title:
--   ADMM subproblems, orbits, subgradients, KKT points, max-affine interpolants, cycle vectors and the two integer Gram matrices
-- statement:
--   xObj and yObj are the subproblem objectives of multiplier-relaxed ADMM (2.3) for min theta1(x) + theta2(y) s.t. x + y = 0 (penalty beta); IsADMMOrbit says each primal iterate minimizes its subproblem and z(k+1) = z(k) - gamma beta (x(k+1) + y(k+1)); HasUniqueUpdates says these minimizers are unique; IsSubgradient, IsKKTPoint (2.6), IsGlobalSolution, IsPolyhedral (max of a nonempty finite family of affine functions), IsAffineOrQuadratic, IsExactPeriod; maxAffine is max{0, <s_k, w - b_k>}; cycleX, cycleQ, cycleP are (3.4); circ is the circulant with entry (i, j) = r(j - i); gramSix and gramTwelve are the integer Gram matrices (4.1)-(4.2) and (5.1).
-- source:
--   Min Tao, Short periodic counterexamples for multiplier-relaxed ADMM, arXiv:2612.20876 (2026), Sections 2 to 5

import Mathlib

/-!
# Definitions for Min Tao, "Short periodic counterexamples for multiplier-relaxed ADMM"
(arXiv:2612.20876, 2026)

Problem (2.4): minimize `θ₁ x + θ₂ y` subject to `x + y = 0`, with `x, y` in a real inner product
space. Multiplier-relaxed ADMM (2.3) with penalty `β` and dual relaxation `γ`:
* `x^{k+1}` minimizes `θ₁ x - ⟪z^k, x + y^k⟫ + β/2 ‖x + y^k‖²`,
* `y^{k+1}` minimizes `θ₂ y - ⟪z^k, x^{k+1} + y⟫ + β/2 ‖x^{k+1} + y‖²`,
* `z^{k+1} = z^k - γ β (x^{k+1} + y^{k+1})`.
-/

namespace Tao2026ADMM

open scoped RealInnerProductSpace

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The `x`-subproblem objective of (2.3a) for problem (2.4) (`A = B = I`, `b = 0`). -/
noncomputable def xObj (θ₁ : E → ℝ) (β : ℝ) (y z : E) (x : E) : ℝ :=
  θ₁ x - ⟪z, x + y⟫ + β / 2 * ‖x + y‖ ^ 2

/-- The `y`-subproblem objective of (2.3b) for problem (2.4). -/
noncomputable def yObj (θ₂ : E → ℝ) (β : ℝ) (x z : E) (y : E) : ℝ :=
  θ₂ y - ⟪z, x + y⟫ + β / 2 * ‖x + y‖ ^ 2

/-- `(x, y, z) : ℕ → E` is an orbit of multiplier-relaxed ADMM (2.3) for problem (2.4) with
penalty `β` and relaxation factor `γ`: at every step the primal updates are minimizers of the
subproblems and the multiplier is updated by (2.3c). -/
def IsADMMOrbit (θ₁ θ₂ : E → ℝ) (β γ : ℝ) (x y z : ℕ → E) : Prop :=
  ∀ k, IsMinOn (xObj θ₁ β (y k) (z k)) Set.univ (x (k + 1)) ∧
    IsMinOn (yObj θ₂ β (x (k + 1)) (z k)) Set.univ (y (k + 1)) ∧
    z (k + 1) = z k - (γ * β) • (x (k + 1) + y (k + 1))

/-- Along the orbit, both primal subproblems have unique minimizers. -/
def HasUniqueUpdates (θ₁ θ₂ : E → ℝ) (β : ℝ) (x y z : ℕ → E) : Prop :=
  ∀ k, (∀ x', IsMinOn (xObj θ₁ β (y k) (z k)) Set.univ x' → x' = x (k + 1)) ∧
    (∀ y', IsMinOn (yObj θ₂ β (x (k + 1)) (z k)) Set.univ y' → y' = y (k + 1))

/-- `g` is a subgradient of `θ` at `u`. -/
def IsSubgradient (θ : E → ℝ) (u g : E) : Prop :=
  ∀ w, θ u + ⟪g, w - u⟫ ≤ θ w

/-- KKT point (2.6) of problem (2.4). -/
def IsKKTPoint (θ₁ θ₂ : E → ℝ) (x y z : E) : Prop :=
  IsSubgradient θ₁ x z ∧ IsSubgradient θ₂ y z ∧ x + y = 0

/-- `(x, y)` is a global solution of problem (2.4). -/
def IsGlobalSolution (θ₁ θ₂ : E → ℝ) (x y : E) : Prop :=
  x + y = 0 ∧ ∀ x' y', x' + y' = 0 → θ₁ x + θ₂ y ≤ θ₁ x' + θ₂ y'

/-- A finite-valued polyhedral function: the maximum of a nonempty finite family of affine
functions `u ↦ ⟪a, u⟫ + c`, given as a finite set of pairs `(a, c)`. -/
def IsPolyhedral (θ : E → ℝ) : Prop :=
  ∃ (S : Finset (E × ℝ)) (hS : S.Nonempty), ∀ u, θ u = S.sup' hS (fun p => ⟪p.1, u⟫ + p.2)

/-- `θ` is affine or quadratic: `θ u = ⟪Q u, u⟫ + ⟪a, u⟫ + c` for a linear map `Q`. -/
def IsAffineOrQuadratic (θ : E → ℝ) : Prop :=
  ∃ (Q : E →ₗ[ℝ] E) (a : E) (c : ℝ), ∀ u, θ u = ⟪Q u, u⟫ + ⟪a, u⟫ + c

/-- The max-affine interpolant of Lemma 3.1 and (3.6), (5.8): the maximum of `0` and the affine
pieces `w ↦ ⟪s k, w - b k⟫` (piece `k` has slope `s k` and is anchored at the point `b k`). -/
noncomputable def maxAffine {ι : Type*} [Fintype ι] (b s : ι → E) (w : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun o : Option ι => o.elim 0 (fun k => ⟪s k, w - b k⟫))

/-- The cycle vectors (3.4) with cyclic indices in `Fin N` (the paper's index `i ∈ [N]` is `i - 1`
here): `x_i = γ⁻¹ (z_i - z_{i+1}) - y_i`. -/
noncomputable def cycleX {N : ℕ} [NeZero N] (γ : ℝ) (y z : Fin N → E) (i : Fin N) : E :=
  γ⁻¹ • (z i - z (i + 1)) - y i

/-- `q_i = z_i - x_i - y_i` (3.4b). -/
noncomputable def cycleQ {N : ℕ} [NeZero N] (γ : ℝ) (y z : Fin N → E) (i : Fin N) : E :=
  z i - cycleX γ y z i - y i

/-- `p_i = q_i + y_i - y_{i-1}` (3.4c). -/
noncomputable def cycleP {N : ℕ} [NeZero N] (γ : ℝ) (y z : Fin N → E) (i : Fin N) : E :=
  cycleQ γ y z i + y i - y (i - 1)

end General

/-- A sequence has exact period `N`: it is `N`-periodic and no earlier term returns to the start. -/
def IsExactPeriod {α : Type*} (N : ℕ) (s : ℕ → α) : Prop :=
  (∀ k, s (k + N) = s k) ∧ ∀ m, 0 < m → m < N → s m ≠ s 0

/-- The circulant matrix whose first row is `r` and whose later rows are cyclic right shifts:
entry `(i, j)` is `r (j - i)` (indices mod `n`). -/
def circ {n : ℕ} (r : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => r (j - i)

/-- The integer Gram matrix `M = [[A, B], [Bᵀ, C]]` of (4.1), (4.2) (six-cycle construction). -/
def gramSix : Matrix (Fin 6 ⊕ Fin 6) (Fin 6 ⊕ Fin 6) ℤ :=
  Matrix.fromBlocks (circ ![50, -28, 12, -17, 12, -28]) (circ ![224, -129, 152, -63, -34, -151])
    (circ ![224, -129, 152, -63, -34, -151]).transpose (circ ![1617, -556, 7, -517, 7, -556])

/-- The integer Gram matrix `M = [[A, B], [Bᵀ, C]]` of (5.1) (twelve-cycle construction). -/
def gramTwelve : Matrix (Fin 12 ⊕ Fin 12) (Fin 12 ⊕ Fin 12) ℤ :=
  Matrix.fromBlocks (circ ![178, -97, 119, -63, 6, -28, -51, -28, 6, -63, 119, -97])
    (circ ![864, -342, 705, -202, 181, -202, -185, -340, -23, -477, 501, -480])
    (circ ![864, -342, 705, -202, 181, -202, -185, -340, -23, -477, 501, -480]).transpose
    (circ ![4822, -1352, 3331, -1860, 370, -2349, -1101, -2349, 370, -1860, 3331, -1352])

end Tao2026ADMM


