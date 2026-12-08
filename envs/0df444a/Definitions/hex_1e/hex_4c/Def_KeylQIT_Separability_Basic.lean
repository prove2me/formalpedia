-- Prove2me | Definitions.hex_1e.hex_4c.Def_KeylQIT_Separability_Basic
-- name    : KeylQIT_Separability_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:17:05.082584+00:00
-- url     : https://prove2.me/theorems/1e4c0229-424c-53f6-8548-3c093dd3a620
-- title:
--   Definition 2.4.4 and Eqs. (2.23), (2.25): the partial transpose $(\mathrm{Id}\otimes\Theta)\rho$, ppt-states and the reduction criterion
-- statement:
--   Let $H$, $K$ be finite dimensional (finite index types, $H$ the first factor) and $\rho$ an operator on $H\otimes K$ (a matrix indexed by $H\times K$).
--
--   * **Partial transpose** (Eq. (2.23), p. 22): $(\mathrm{Id}\otimes\Theta)\rho$ with $\Theta A=A^T$ the transposition in the fixed canonical basis of $K$; entrywise $((\mathrm{Id}\otimes\Theta)\rho)_{(i,k),(j,l)}=\rho_{(i,l),(j,k)}$.
--   * **ppt-state** (Definition 2.4.4, p. 23): $(\mathrm{Id}\otimes\Theta)\rho\ge0$ (positive semidefinite); otherwise npt.
--   * **Reduction criterion** (Eq. (2.25), p. 23): $1\otimes\rho_K-\rho\ge0$ and $\rho_H\otimes1-\rho\ge0$, where $\rho_K$ is the restriction of $\rho$ to $K$ (partial trace over $H$) and $\rho_H$ the restriction to $H$ (partial trace over $K$).
--
--   **Formalization Note** The page writes $1\otimes\mathrm{tr}_2(\rho)-\rho\ge0$, $\mathrm{tr}_1(\rho)\otimes1-\rho\ge0$. These are $(T^*\otimes\mathrm{Id})\rho$ and $(\mathrm{Id}\otimes T^*)\rho$ for the reduction map $T^*(\sigma)=(\mathrm{tr}\,\sigma)1-\sigma$ from which the page derives (2.25), and they are operators on $H\otimes K$ only if $\mathrm{tr}_2(\rho)$ lives on $K$ and $\mathrm{tr}_1(\rho)$ on $H$; this is the reading taken (it is forced when $\dim H\ne\dim K$, e.g. $2\times3$). Positivity of the partial transpose does not depend on the basis used for $\Theta$.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Eq. (2.23), p. 22; Definition 2.4.4, p. 23; Eq. (2.25), p. 23

import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel

open scoped Matrix Kronecker ComplexOrder

namespace KeylQIT.Separability

/-!
# Partial transpose, ppt states and the reduction criterion

M. Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, Section 2.4,
pp. 22–23 (PDF 23–24).

A bipartite system `H ⊗ K` (finite dimensional, `H` the first factor) is modelled by the finite
index types `H`, `K`; an operator on `H ⊗ K`, and (through `ρ(A) = tr(ρA)`) a functional in
`B*(H ⊗ K)`, is a matrix indexed by `H × K`. A state is a density matrix
(`QAlgorithms.IsDensityMatrix`: positive semidefinite, trace one). `(Id ⊗ T)ρ` is the published
`QAlgorithms.idTensorSuperop T ρ`, which applies `T` to every block
`(ρ_{(i,k),(j,l)})_{k,l}` of `ρ`, i.e. to the second tensor factor.
-/

variable {H K : Type*} [Fintype H] [Fintype K]

/-- **Partial transpose** `(Id ⊗ Θ)ρ`, Eq. (2.23), p. 22: the transposition `Θ A = Aᵀ` in the
fixed (canonical) basis of the second factor `K`, applied to the second tensor factor.
Entrywise `((Id ⊗ Θ)ρ)_{(i,k),(j,l)} = ρ_{(i,l),(j,k)}`. -/
def partialTranspose (ρ : Matrix (H × K) (H × K) ℂ) : Matrix (H × K) (H × K) ℂ :=
  QAlgorithms.idTensorSuperop (R := H) (fun X : Matrix K K ℂ => Xᵀ) ρ

/-- **ppt-state**, Definition 2.4.4, p. 23: `(Id ⊗ Θ)ρ ≥ 0` (positive semidefinite). A state that
is not ppt is an npt-state. -/
def IsPPT (ρ : Matrix (H × K) (H × K) ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- **Reduction criterion**, Eq. (2.25), p. 23: `1 ⊗ ρ_K − ρ ≥ 0` and `ρ_H ⊗ 1 − ρ ≥ 0`, where
`ρ_K = QAlgorithms.traceLeft ρ` is the restriction of `ρ` to the second factor `K` (trace over
`H`) and `ρ_H = QAlgorithms.traceRight ρ` the restriction to the first factor `H` (trace over `K`).

**Formalization Note** The page writes `1 ⊗ tr₂(ρ) − ρ ≥ 0, tr₁(ρ) ⊗ 1 − ρ ≥ 0`. For the
operators to act on `H ⊗ K` when `dim H ≠ dim K` (e.g. the `2 × 3` case of Proposition 2.4.5),
`tr₂(ρ)` must be the restriction to the second factor and `tr₁(ρ)` the restriction to the first;
these are `(T ⊗ Id)ρ` and `(Id ⊗ T)ρ` for the reduction map `T(σ) = (tr σ)1 − σ` that the page
uses to derive (2.25). -/
def SatisfiesReduction [DecidableEq H] [DecidableEq K] (ρ : Matrix (H × K) (H × K) ℂ) : Prop :=
  ((1 : Matrix H H ℂ) ⊗ₖ QAlgorithms.traceLeft ρ - ρ).PosSemidef ∧
    (QAlgorithms.traceRight ρ ⊗ₖ (1 : Matrix K K ℂ) - ρ).PosSemidef

/-- Sanity check: the partial transpose is `ρ_{(i,k),(j,l)} ↦ ρ_{(i,l),(j,k)}`. -/
example (ρ : Matrix (H × K) (H × K) ℂ) (p q : H × K) :
    partialTranspose ρ p q = ρ (p.1, q.2) (q.1, p.2) := rfl

/-- Sanity check: `(Id ⊗ Θ)(A ⊗ B) = A ⊗ Bᵀ`. -/
example (A : Matrix H H ℂ) (B : Matrix K K ℂ) :
    partialTranspose (A ⊗ₖ B) = A ⊗ₖ Bᵀ := by
  ext p q; rfl

end KeylQIT.Separability


