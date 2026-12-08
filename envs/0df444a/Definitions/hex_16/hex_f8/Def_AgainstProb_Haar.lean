-- Prove2me | Definitions.hex_16.hex_f8.Def_AgainstProb_Haar
-- name    : AgainstProb_Haar
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:31:23.893283+00:00
-- url     : https://prove2.me/theorems/16f81a84-62cb-5825-9483-e7c3065b5bba
-- title:
--   The function D^ρ_ψ on U(d) (B.9), the min-entropy, the 2-norm and the Haar probability measure on U(d)
-- statement:
--   On $\mathbb C^d$ (`Fin d → ℂ`):
--
--   1. $U(d)$ is `Matrix.unitaryGroup (Fin d) ℂ` with the Borel σ-algebra; it is compact, and `haarU d` is its normalized Haar measure (a probability measure, left invariant).
--   2. A density matrix is positive semidefinite with trace $1$; a unit vector has $\sum_i|\psi_i|^2=1$.
--   3. $\lambda_{\max}(\rho)=\sup_{\|x\|=1}\operatorname{Re}\langle x,\rho x\rangle$, and $H_{\min}(\rho)=-\log_2\lambda_{\max}(\rho)$, so $2^{-H_{\min}(\rho)}=\lambda_{\max}(\rho)$.
--   4. (B.9) $D^\rho_\psi(U)=|\langle\psi|U\rho U^\dagger|\psi\rangle-1/d|$.
--   5. $\|X\|_2=(\sum_{ij}|X_{ij}|^2)^{1/2}=(\operatorname{tr}X^\dagger X)^{1/2}$.
-- source:
--   arXiv:2601.18872v2, Section B.1, (B.9), p. 22; (B.18), p. 23

import Mathlib

/-!
Finite-dimensional layer for Hausmann and Renner, arXiv:2601.18872v2, Section B.1 (pp. 22-23):
the function `D^ρ_ψ` (B.9) on the unitary group `U(d)`, the min-entropy `H_min`, the 2-norm and
the Haar probability measure on `U(d)`.

Conventions. `H = ℂ^d` (`Fin d → ℂ`); `U(H) = Matrix.unitaryGroup (Fin d) ℂ` with the subspace
topology of `ℂ^{d×d}` and its Borel σ-algebra; Haar is the normalized Haar measure (total mass
one) on this compact group. `2^{−H_min(ρ)} = λ_max(ρ)`, the largest eigenvalue of `ρ`, written
variationally as `sup_{‖x‖ = 1} ⟨x, ρ x⟩`; `log` is `log₂`. The 2-norm is the Frobenius norm
`‖X‖₂ = (tr X†X)^{1/2} = (Σ_{ij} |X_ij|²)^{1/2}` (as in (B.18)).
-/

noncomputable section

namespace AgainstProb

open MeasureTheory Matrix
open scoped ENNReal ComplexOrder

/-- The unitary group `U(d)`. -/
abbrev Ud (d : ℕ) : Type := Matrix.unitaryGroup (Fin d) ℂ

/-- The Borel σ-algebra on `U(d)`. -/
instance instMeasurableSpaceUd (d : ℕ) : MeasurableSpace (Ud d) := borel _

instance instBorelSpaceUd (d : ℕ) : BorelSpace (Ud d) := ⟨rfl⟩

/-- `U(d)` is compact: it is closed and its entries are bounded by one. -/
instance instCompactSpaceUd (d : ℕ) : CompactSpace (Ud d) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hc : IsCompact (Set.pi Set.univ fun _ : Fin d => Set.pi Set.univ fun _ : Fin d =>
      Metric.closedBall (0 : ℂ) 1 : Set (Matrix (Fin d) (Fin d) ℂ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine IsCompact.of_isClosed_subset hc isClosed_unitary ?_
  intro A hA i _ j _
  simpa using entry_norm_bound_of_unitary hA i j

/-- The normalized Haar measure on `U(d)`. -/
def haarU (d : ℕ) : Measure (Ud d) := Measure.haarMeasure ⊤

/-- `haarU d` is a probability measure. -/
instance instIsProbabilityMeasureHaarU (d : ℕ) : IsProbabilityMeasure (haarU d) := by
  constructor
  simpa [haarU] using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Ud d)))

/-- `haarU d` is left invariant (a Haar measure). -/
instance instIsHaarMeasureHaarU (d : ℕ) : (haarU d).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure _

/-- A density matrix on `ℂ^d`: positive semidefinite with trace one. -/
def IsDensityMatrix {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A unit vector of `ℂ^d`. -/
def IsUnitVec {d : ℕ} (ψ : Fin d → ℂ) : Prop := ∑ i, ‖ψ i‖ ^ 2 = 1

/-- `λ_max(ρ) = sup_{‖x‖ = 1} Re ⟨x, ρ x⟩` (the largest eigenvalue of a Hermitian `ρ`). -/
def lamMax {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ⨆ x : {x : Fin d → ℂ // IsUnitVec x}, (star x.1 ⬝ᵥ ρ *ᵥ x.1).re

/-- The min-entropy `H_min(ρ) = −log₂ λ_max(ρ)`, i.e. `2^{−H_min(ρ)} = λ_max(ρ)`. -/
def Hmin {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ := -Real.logb 2 (lamMax ρ)

/-- (B.9): `D^ρ_ψ(U) = |⟨ψ| U ρ U† |ψ⟩ − 1/d|`. -/
def Dfun {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (ψ : Fin d → ℂ) (U : Ud d) : ℝ :=
  ‖star ψ ⬝ᵥ ((U : Matrix (Fin d) (Fin d) ℂ) * ρ * star (U : Matrix (Fin d) (Fin d) ℂ)) *ᵥ ψ
      - ((d : ℂ))⁻¹‖

/-- The 2-norm (Frobenius norm) `‖X‖₂ = (Σ_{ij} |X_ij|²)^{1/2}`. -/
def frob {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) : ℝ := Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2)

end AgainstProb


