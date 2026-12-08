-- Prove2me | Definitions.hex_c2.hex_fe.Def_WernerNondistill_DoubleSkew
-- name    : WernerNondistill_DoubleSkew
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:38:16.103003+00:00
-- url     : https://prove2.me/theorems/c2fef30f-2c32-5995-893d-ac2facfb1f4e
-- title:
--   $\mathrm{Alt}(U)\otimes\mathrm{Alt}(V)$, the coefficient map $J_H$, the flips $F_U,F_V$, $P_{aa}$, Schmidt rank across $H{:}H$ and the value set of $\|\cdot\|_{S(2)}$
-- statement:
--   Let $H=U\otimes V$ with fixed bases; $^T$ is the plain (unconjugated) transpose.
--
--   - $\mathrm{Alt}(E)=\{L:L^T=-L\}$, and $\mathrm{Alt}(U)\otimes\mathrm{Alt}(V)\subseteq L(U\otimes V)$ is the complex span of the products $A\otimes B$ with $A^T=-A$, $B^T=-B$.
--   - $J_H(X)=\sum_{a,b}X_{ab}h_a\otimes h_b$ (12); for $\psi\in H\otimes H$, $\mathrm{SR}_{H:H}(\psi)$ is the rank of its coefficient matrix (13).
--   - On $H\otimes H\cong(U\otimes U)\otimes(V\otimes V)$, $F_U$ swaps the two $U$ factors and $F_V$ the two $V$ factors; $P_{aa}=\frac14(I-F_U)(I-F_V)$ (33).
--   - For $Q$ on $H\otimes H$, `sr2Values Q` is the set of $\langle\psi,Q\psi\rangle$ over unit $\psi$ with $\mathrm{SR}_{H:H}(\psi)\le2$; $\|Q\|_{S(2)}$ (47) is its supremum.
--
--   **Formalization Note.** The supremum (47) is not given a Lean definition: Corollary 4.3 states `IsLUB` of the value set, so no default value of `sSup` can enter.
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Sec. 2.1, p. 4; Sec. 4, p. 7; Eq. (47), p. 9

import Mathlib

/-!
# `Alt(U) ⊗ Alt(V)`, the coefficient map `J_H`, the flips `F_U`, `F_V`, `P_aa`, Schmidt rank and
`‖·‖_S(2)`

Bharti, Gajjala, Haug, arXiv:2607.24479v1, Sec. 2.1, p. 4; Sec. 4, p. 7; Eq. (47), p. 9:

* "If `H` has orthonormal basis `(h_a)`, define the coefficient map `J_H : L(H) → H ⊗ H`,
  `J_H(X) = ∑_{a,b} X_{ab} h_a ⊗ h_b` (12). … the notation `SR_{H:H}` denotes its Schmidt rank across
  the bipartition between the first and second copies of `H`."
* "For a Hilbert space `E`, let `Alt(E) := {L ∈ L(E) : Lᵀ = −L}`. Set `H = U ⊗ V`. After regrouping
  `H ⊗ H ≅ (U ⊗ U) ⊗ (V ⊗ V)`, let `F_U` swap the two `U` factors and let `F_V` swap the two `V`
  factors. … `P_aa := ¼ (I − F_U)(I − F_V)` (33)."
* "For a positive operator `Q` on `H ⊗ H`, define `‖Q‖_S(2) := sup_{‖ψ‖=1, SR_{H:H}(ψ)≤2} ⟨ψ, Qψ⟩`
  (47)."

**Encoding.** `ᵀ` is the plain (unconjugated) transpose in the fixed basis (`Matrix.transpose`).
`Alt(U) ⊗ Alt(V) ⊆ L(U ⊗ V)` is the complex span of the Kronecker products `A ⊗ B` with `Aᵀ = −A`,
`Bᵀ = −B`. A vector of `H ⊗ H`, `H = U ⊗ V`, is a function on `(U × V) × (U × V)`; its Schmidt rank
across the two copies of `H` is the rank of its coefficient matrix. The supremum (47) is not
defined here: statements use `IsLUB` of the value set `sr2Values Q`, so no junk value of `sSup`
enters.
-/

open Matrix

namespace WernerNondistill

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

/-- `Alt(U) ⊗ Alt(V) ⊆ L(U ⊗ V)`: the complex span of `{A ⊗ B : Aᵀ = −A, Bᵀ = −B}`. -/
def altTensor (U V : Type*) [Fintype U] [Fintype V] :
    Submodule ℂ (Matrix (U × V) (U × V) ℂ) :=
  Submodule.span ℂ {M | ∃ (A : Matrix U U ℂ) (B : Matrix V V ℂ), Aᵀ = -A ∧ Bᵀ = -B ∧
    M = Matrix.kroneckerMap (· * ·) A B}

/-- The coefficient map `J_H(X) = ∑_{a,b} X_{ab} h_a ⊗ h_b` (Eq. (12)), a vector on `H ⊗ H`. -/
def coeffVec {H : Type*} (X : Matrix H H ℂ) : H × H → ℂ :=
  fun p => X p.1 p.2

/-- The coefficient matrix of `ψ ∈ H ⊗ H` across the two copies of `H`; its rank is
`SR_{H:H}(ψ)`. -/
def schmidtMatrix {H : Type*} (ψ : H × H → ℂ) : Matrix H H ℂ :=
  Matrix.of fun a b => ψ (a, b)

/-- `F_U` on `H ⊗ H`, `H = U ⊗ V`: swaps the two `U` indices,
`F_U |(u₁,v₁),(u₂,v₂)⟩ = |(u₂,v₁),(u₁,v₂)⟩`. -/
def flipU (U V : Type*) [DecidableEq U] [DecidableEq V] :
    Matrix ((U × V) × (U × V)) ((U × V) × (U × V)) ℂ :=
  Matrix.of fun p q =>
    if p.1.1 = q.2.1 ∧ p.2.1 = q.1.1 ∧ p.1.2 = q.1.2 ∧ p.2.2 = q.2.2 then 1 else 0

/-- `F_V` on `H ⊗ H`, `H = U ⊗ V`: swaps the two `V` indices,
`F_V |(u₁,v₁),(u₂,v₂)⟩ = |(u₁,v₂),(u₂,v₁)⟩`. -/
def flipV (U V : Type*) [DecidableEq U] [DecidableEq V] :
    Matrix ((U × V) × (U × V)) ((U × V) × (U × V)) ℂ :=
  Matrix.of fun p q =>
    if p.1.2 = q.2.2 ∧ p.2.2 = q.1.2 ∧ p.1.1 = q.1.1 ∧ p.2.1 = q.2.1 then 1 else 0

/-- `P_aa := ¼ (I − F_U)(I − F_V)` (Eq. (33)), the projection onto the vectors antisymmetric in both
pairs. -/
noncomputable def Paa (U V : Type*) [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] :
    Matrix ((U × V) × (U × V)) ((U × V) × (U × V)) ℂ :=
  (1 / 4 : ℂ) • ((1 - flipU U V) * (1 - flipV U V))

/-- The value set of `‖Q‖_S(2)` (Eq. (47)): the numbers `⟨ψ, Qψ⟩` (real part) over unit vectors
`ψ ∈ H ⊗ H` with `SR_{H:H}(ψ) ≤ 2`. -/
def sr2Values {H : Type*} [Fintype H] (Q : Matrix (H × H) (H × H) ℂ) : Set ℝ :=
  {x | ∃ ψ : H × H → ℂ, ∑ p, ‖ψ p‖ ^ 2 = 1 ∧ (schmidtMatrix ψ).rank ≤ 2 ∧
    x = (star ψ ⬝ᵥ (Q *ᵥ ψ)).re}

end WernerNondistill


