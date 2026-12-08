-- Prove2me | Definitions.hex_65.hex_ee.Def_QCMIRecon_Systems
-- name    : QCMIRecon_Systems
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:13.878719+00:00
-- url     : https://prove2.me/theorems/65eeeecd-0cb2-5384-9188-0f7d43bf6c6f
-- title:
--   Tripartite states, the marginals $\rho_{BC}$, $\rho_{BR}$, $\Lambda\otimes\mathrm{id}_R$ and the reconstructed state $\Lambda\otimes\mathrm{id}_R(\rho_{BR})$
-- statement:
--   All systems are finite dimensional. A tripartite operator $\rho_{BCR}$ is a complex matrix indexed by $(B\times C)\times R$; a **state** is a positive semidefinite matrix of trace one. The **maximally mixed state** is $\tau=I/\dim$. The marginals are $\rho_{BC}=\operatorname{tr}_R\rho_{BCR}$ and $\rho_{BR}=\operatorname{tr}_C\rho_{BCR}$.
--
--   For a map $\Lambda$ from operators on $a$ to operators on $b$, $(\Lambda\otimes\mathrm{id}_r)(X)$ applies $\Lambda$ blockwise:
--
--   $$
--   (\Lambda\otimes\mathrm{id}_r)\Big(\sum_{s,s'}X_{ss'}\otimes|s\rangle\langle s'|\Big)=\sum_{s,s'}\Lambda(X_{ss'})\otimes|s\rangle\langle s'|.
--   $$
--
--   A **reconstruction channel** is a quantum channel $\Lambda:B\to BC$, and the **reconstructed state** of $\rho_{BCR}$ is $\Lambda\otimes\mathrm{id}_R(\rho_{BR})$, an operator on the same space $BCR$.
--
--   **Formalization Note** Partial traces are the published `WildeQIT.partialTraceRight` (for $\operatorname{tr}_C$ after moving $C$ to the right). `chanTensorId` takes any function on matrices; for a linear $\Lambda$ it is the tensor product map.
-- source:
--   Brandão, Harrow, Oppenheim, Strelchuk, Quantum Conditional Mutual Information, Reconstructed States, and State Redistribution, arXiv:1411.4921v4, pp. 1–3 (reconstruction channels, p. 1; τ, p. 3)

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

open Matrix

namespace QCMIRecon

/-!
# Tripartite states, marginals and reconstructed states

Brandão, Harrow, Oppenheim, Strelchuk, *Quantum Conditional Mutual Information, Reconstructed
States, and State Redistribution*, arXiv:1411.4921v4, p. 1 (reconstruction channels
`Λ : B → BC` and the reconstructed state `Λ ⊗ id_R(ρ_BR)`) and p. 3 (the maximally mixed state `τ`).

All systems are finite dimensional: a system is a finite index type and an operator on it a complex
matrix. A tripartite operator `ρ_BCR` is a matrix indexed by `(B × C) × R` (Mathlib's Kronecker
convention). A state is `QAlgorithms.IsDensityMatrix` (positive semidefinite, trace one).

* `maxMixed ι = I / dim` is the maximally mixed state `τ`.
* `margBC ρ = tr_R ρ_BCR` and `margBR ρ = tr_C ρ_BCR` are the marginals, computed with the published
  partial trace `WildeQIT.partialTraceRight` (after moving `C` to the right for `tr_C`).
* `chanTensorId Λ X = (Λ ⊗ id_R)(X)` applies a map on `a`-operators blockwise to an operator on
  `a × r`: `(Λ ⊗ id_R)(Σ_{r,r'} X_{rr'} ⊗ |r⟩⟨r'|) = Σ_{r,r'} Λ(X_{rr'}) ⊗ |r⟩⟨r'|`.
* `recon Λ ρ = (Λ ⊗ id_R)(ρ_BR)` is the state reconstructed from `ρ_BR` by `Λ : B → BC`; it lives on
  the same space `(B × C) × R` as `ρ_BCR`.
-/

/-- The maximally mixed state `τ = I / dim` on a finite system `ι`. -/
noncomputable def maxMixed (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)

/-- Regrouping `(B × C) × R ≃ (B × R) × C`, used to trace out the middle system `C`. -/
def swapCR (B C R : Type) : (B × C) × R ≃ (B × R) × C where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun y := ((y.1.1, y.2), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The marginal `ρ_BC = tr_R ρ_BCR`. -/
def margBC {B C R : Type} [Fintype R] (ρ : Matrix ((B × C) × R) ((B × C) × R) ℂ) :
    Matrix (B × C) (B × C) ℂ :=
  WildeQIT.partialTraceRight ρ

/-- The marginal `ρ_BR = tr_C ρ_BCR`. -/
def margBR {B C R : Type} [Fintype C] (ρ : Matrix ((B × C) × R) ((B × C) × R) ℂ) :
    Matrix (B × R) (B × R) ℂ :=
  WildeQIT.partialTraceRight (ρ.reindex (swapCR B C R) (swapCR B C R))

/-- `(Λ ⊗ id_r)(X)`: the map `Λ` on the first factor applied blockwise to an operator `X` on `a × r`,
`(Λ ⊗ id)(X)_{(j,s),(j',s')} = Λ(X_{s s'})_{j j'}` with `(X_{s s'})_{i i'} = X_{(i,s),(i',s')}`.
For a linear `Λ` this is the tensor product map `Λ ⊗ id_r`. -/
def chanTensorId {a b r : Type} (Λ : Matrix a a ℂ → Matrix b b ℂ)
    (X : Matrix (a × r) (a × r) ℂ) : Matrix (b × r) (b × r) ℂ :=
  Matrix.of fun p q => Λ (Matrix.of fun i i' => X (i, p.2) (i', q.2)) p.1 q.1

/-- The reconstructed state `(Λ ⊗ id_R)(ρ_BR)` of `ρ_BCR` under a map `Λ : B → BC` (p. 1). -/
def recon {B C R : Type} [Fintype C]
    (Λ : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ)
    (ρ : Matrix ((B × C) × R) ((B × C) × R) ℂ) : Matrix ((B × C) × R) ((B × C) × R) ℂ :=
  chanTensorId (⇑Λ) (margBR ρ)

end QCMIRecon


