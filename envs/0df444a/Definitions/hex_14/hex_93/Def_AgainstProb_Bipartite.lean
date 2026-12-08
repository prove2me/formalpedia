-- Prove2me | Definitions.hex_14.hex_93.Def_AgainstProb_Bipartite
-- name    : AgainstProb_Bipartite
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:50.833244+00:00
-- url     : https://prove2.me/theorems/1493e97d-5a11-544d-a117-0541e4df5eea
-- title:
--   Local measurements M⊗ and measurements with separable effects on H_A ⊗ H_B = ℓ²(ℕ × ℕ)
-- statement:
--   $H_A=H_B=\ell^2(\mathbb N)$ and $H_A\otimes H_B=\ell^2(\mathbb N\times\mathbb N)$ with $e_i\otimes e_j\mapsto e_{(i,j)}$. An operator $T$ on $\ell^2(\mathbb N\times\mathbb N)$ is $A\otimes B$ (`IsTensorOf`) when $\langle e_{(i,j)},Te_{(k,l)}\rangle=\langle e_i,Ae_k\rangle\langle e_j,Be_l\rangle$ for all $i,j,k,l$.
--
--   1. **Local measurements $\mathcal M_\otimes$ (Section 2, proof of Corollary 7).** A POVM $N$ on $H_A\otimes H_B$ is in $\mathcal M_\otimes$ if there are POVMs $M_A,M_B$ on $\ell^2(\mathbb N)$ and a measurable bijection $\varphi:\Omega_N\to\Omega_A\times\Omega_B$ (product σ-algebra) with $N(\varphi^{-1}(F_A\times F_B))=M_A(F_A)\otimes M_B(F_B)$ for all measurable $F_A,F_B$.
--   2. **Separable effects (Remark B.12).** $E$ is separable if it is in the weak-operator closure of the cone of finite sums $\sum_m P_m\otimes Q_m$ with $P_m,Q_m\ge0$. $\mathcal M_{\mathrm{sep}}$ is the set of POVMs all of whose effects are separable.
--
--   **Formalization Note** Each separable infinite-dimensional $H_X$ is unitarily equivalent to $\ell^2(\mathbb N)$, and robustness and fragility are invariant under unitary equivalence. Bounded operators are determined by their matrix elements. The WOT closure contains the norm and strong closures.
-- source:
--   arXiv:2601.18872v2, Section 2, p. 2; proof of Corollary 7, p. 29; Remark B.12, p. 30

import Mathlib
import Definitions.hex_9c.hex_eb.Def_AgainstProb_Quantum

/-!
Bipartite layer for Hausmann and Renner, arXiv:2601.18872v2: local (product) measurements `M⊗`
(Section 2, p. 2; proof of Corollary 7, p. 29) and measurements with separable effects
(Remark B.12, p. 30).

Encoding. `H_A` and `H_B` are separable infinite-dimensional complex Hilbert spaces; each is
unitarily equivalent to `ℓ²(ℕ)` and the Hilbert tensor product `H_A ⊗ H_B` to `ℓ²(ℕ × ℕ)` with
`e_i ⊗ e_j ↦ e_(i,j)`. Robustness, fragility and `d_M` are invariant under this unitary
equivalence, so `H_A = H_B = ℓ²(ℕ)` and `H_AB = ℓ²(ℕ × ℕ)`. An operator `T` on `ℓ²(ℕ × ℕ)` is
`A ⊗ B` iff its matrix elements are `⟨e_(i,j), T e_(k,l)⟩ = ⟨e_i, A e_k⟩ ⟨e_j, B e_l⟩` (bounded
operators are determined by their matrix elements).

A product POVM `M_A ⊗ M_B` lives on `(Ω_A × Ω_B, Σ_A ⊗ Σ_B)` and satisfies
`(M_A ⊗ M_B)(F_A × F_B) = M_A(F_A) ⊗ M_B(F_B)` on rectangles (which determines it). Since an
outcome space is a field of the POVM, membership in `M⊗` is stated up to a measurable bijection
`Ω ≃ᵐ Ω_A × Ω_B` (relabelling outcomes; `‖P_M(·)‖₁` and hence `d_M` are unchanged).
-/

noncomputable section

namespace AgainstProb

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-- `H_A = H_B = ℓ²(ℕ)`. -/
abbrev L2N : Type := lp (fun _ : ℕ => ℂ) 2

/-- `H_A ⊗ H_B = ℓ²(ℕ × ℕ)`. -/
abbrev L2NN : Type := lp (fun _ : ℕ × ℕ => ℂ) 2

/-- The basis vector `|i⟩` of `ℓ²(ℕ)`. -/
def e1 (i : ℕ) : L2N := lp.single 2 i (1 : ℂ)

/-- The basis vector `|i⟩|j⟩ = e_(i,j)` of `ℓ²(ℕ × ℕ)`. -/
def e2 (i j : ℕ) : L2NN := lp.single 2 (i, j) (1 : ℂ)

/-- `T = A ⊗ B` on `ℓ²(ℕ × ℕ)`: `⟨e_(i,j), T e_(k,l)⟩ = ⟨e_i, A e_k⟩ ⟨e_j, B e_l⟩`. -/
def IsTensorOf (T : L2NN →L[ℂ] L2NN) (A B : L2N →L[ℂ] L2N) : Prop :=
  ∀ i j k l : ℕ, ⟪e2 i j, T (e2 k l)⟫_ℂ = ⟪e1 i, A (e1 k)⟫_ℂ * ⟪e1 j, B (e1 l)⟫_ℂ

/-- `M⊗`: the local (product) measurements `M_A ⊗ M_B` on `H_A ⊗ H_B` (up to relabelling of the
outcome space by a measurable bijection with `Ω_A × Ω_B`). -/
def prodPOVMs : Set (POVM L2NN) :=
  {N | ∃ (MA MB : POVM L2N) (φ : N.Ω ≃ᵐ MA.Ω × MB.Ω),
    ∀ FA : Set MA.Ω, ∀ FB : Set MB.Ω, MeasurableSet FA → MeasurableSet FB →
      IsTensorOf (N.eff (φ ⁻¹' (FA ×ˢ FB))) (MA.eff FA) (MB.eff FB)}

/-- Remark B.12 (reading): an operator `E` on `H_A ⊗ H_B` is separable if it lies in the
weak-operator closure of the cone of finite sums `Σ_m P_m ⊗ Q_m` with `P_m, Q_m ≥ 0`: for all
finitely many vectors `x_r, y_r` and `ε > 0` some such sum `T` has `|⟨x_r, (E − T) y_r⟩| < ε`. -/
def IsSeparableOp (E : L2NN →L[ℂ] L2NN) : Prop :=
  ∀ (n : ℕ) (x y : Fin n → L2NN) (ε : ℝ), 0 < ε →
    ∃ (m : ℕ) (P Q : Fin m → L2N →L[ℂ] L2N) (T : Fin m → L2NN →L[ℂ] L2NN),
      (∀ i, 0 ≤ P i ∧ 0 ≤ Q i ∧ IsTensorOf (T i) (P i) (Q i)) ∧
        ∀ r, ‖⟪x r, (E - ∑ i, T i) (y r)⟫_ℂ‖ < ε

/-- `M_sep`: all measurements on `H_A ⊗ H_B` whose effects are separable (Remark B.12). -/
def sepPOVMs : Set (POVM L2NN) :=
  {N | ∀ F : Set N.Ω, MeasurableSet F → IsSeparableOp (N.eff F)}

end AgainstProb


