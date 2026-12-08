-- Prove2me | Definitions.hex_c0.hex_20.Def_QNonlinSingle_Design
-- name    : QNonlinSingle_Design
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:24.853328+00:00
-- url     : https://prove2.me/theorems/c020991b-ac26-521e-bab6-61e2b7734dee
-- title:
--   Relative-error approximate unitary designs (S8)
-- statement:
--   For a measure $\nu$ on $U(d)$ and $k\in\mathbb N$, `choiTwirl ν k` is the Choi matrix $J(\Phi_\nu)=\sum_{i,j}|i\rangle\langle j|\otimes\Phi_\nu(|i\rangle\langle j|)$ of the $k$-fold twirl $\Phi_\nu(A)=\mathbb E_{U\sim\nu}[U^{\otimes k}AU^{\dagger\otimes k}]$ (S7), with entries $J[(i,a),(j,b)]=\mathbb E[(U^{\otimes k})_{ai}\overline{(U^{\otimes k})_{bj}}]$, read off the published moment operator `momentOp`.
--
--   `IsApproxDesign μH ν k ε` ($\nu$ is an $\varepsilon$-approximate unitary $k$-design relative to the Haar measure $\mu_H$, (S8)): $\nu$ is a probability measure and $(1-\varepsilon)\Phi_H\preccurlyeq\Phi_\nu\preccurlyeq(1+\varepsilon)\Phi_H$, where $\Phi\preccurlyeq\Phi'$ means that $\Phi'-\Phi$ is completely positive; by Choi's theorem this is positive semidefiniteness of $J(\Phi_\nu)-(1-\varepsilon)J(\Phi_H)$ and of $(1+\varepsilon)J(\Phi_H)-J(\Phi_\nu)$. Theorems pair it with `IsHaarProb μH`.
-- source:
--   arXiv:2605.09958v2, SM Eqs. (S7)–(S8), pp. 2–3 (PDF 12–13)

import Mathlib
import Definitions.hex_e8.hex_5d.Def_RandomGateDesign_MasterBound_Moments

open MeasureTheory
open scoped ComplexOrder

noncomputable section

namespace QNonlinSingle

open RandomGateDesign.MasterBound

/-! Relative-error approximate unitary designs (arXiv:2605.09958v2, SM Eqs. (S7)–(S8), p. 3).
Exact designs and the Haar measure are the published `RandomGateDesign.MasterBound.IsHaarProb`
and `IsExactDesign` (moment operator of `U^{⊗k} ⊗ Ū^{⊗k}`, equivalently `Φ_ℰ = Φ_H` on all of
`L(H^{⊗k})`). -/

/-- The Choi matrix `J(Φ_ν) = Σ_{i,j} |i⟩⟨j| ⊗ Φ_ν(|i⟩⟨j|)` of the `k`-fold twirl
`Φ_ν(A) = E_{U∼ν}[U^{⊗k} A U^{†⊗k}]` (S7), indexed by pairs (input index, output index):
`J[(i,a),(j,b)] = E[(U^{⊗k})_{a i} \overline{(U^{⊗k})_{b j}}]`, read off the moment operator. -/
def choiTwirl {d : ℕ} (ν : Measure (U d)) (k : ℕ) :
    Matrix ((Fin k → Fin d) × (Fin k → Fin d)) ((Fin k → Fin d) × (Fin k → Fin d)) ℂ :=
  fun x y => momentOp ν k (x.2, y.2) (x.1, y.1)

/-- `ν` is a `μ`-approximate unitary `k`-design relative to the Haar measure `μH` (S8):
`(1−ε)Φ_H ≼ Φ_ν ≼ (1+ε)Φ_H`, where `Φ ≼ Φ'` means that `Φ' − Φ` is completely positive,
i.e. (Choi's theorem) that the Choi matrix of `Φ' − Φ` is positive semidefinite. -/
def IsApproxDesign {d : ℕ} (μH ν : Measure (U d)) (k : ℕ) (ε : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧
    (choiTwirl ν k - ((1 - ε : ℝ) : ℂ) • choiTwirl μH k).PosSemidef ∧
    (((1 + ε : ℝ) : ℂ) • choiTwirl μH k - choiTwirl ν k).PosSemidef

end QNonlinSingle


