-- Prove2me | Definitions.hex_dd.hex_26.Def_Young_Hybrid_BilCalc
-- name    : Young_Hybrid_BilCalc
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:44:33.431181+00:00
-- url     : https://prove2.me/theorems/dd26a865-909a-56a7-a2e4-10860e5366b9
-- title:
--   Young hybrid large sieve: BilCalc definitions
-- statement:
--   Definitions for module `BilCalc` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.BetaOK`: Admissible coefficients: continuous with compact support.
--   - `Young.Hybrid.BetaIn`: Admissible coefficients supported in $S$.
--   - `Young.Hybrid.bnrm`: $\|\beta \| = (Σ_j \int  |\beta _j|^2)^{1/2}$.
--   - `Young.Hybrid.bilForm`: The bilinear form $Σ_{j_1, j_2} \int \int  \bar \beta _1 \beta _2 K$.
--   - `Young.Hybrid.BilBound`: **Bilinear bound.**
--   - `Young.Hybrid.KCont`: Joint continuity of a kernel in $(t_1, t_2)$.
--   - `Young.Hybrid.sideSum`: The side sums $A(c) = Σ_j \int  \beta _j(t) \Lambda _j(t, c) dt$.
--   - `Young.Hybrid.SideSieve`: **The side large sieve**: $Σ_{c \in  P} |Σ_j \int  \beta _j \Lambda _j(\cdot , c)|^2 \le  D \|\beta \|^2$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/BilCalc.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# A calculus of bilinear bounds (Theorem 1.5, stage E2)

For finite index sets `J₁, J₂` and a kernel `K(j₁, t₁, j₂, t₂)`, `BilBound J₁ J₂ S₁ S₂ K B` says
`|Σ_{j₁, j₂} ∫∫ \bar β₁(j₁, t₁) β₂(j₂, t₂) K(j₁, t₁, j₂, t₂)| ≤ B ‖β₁‖ ‖β₂‖` for all continuous,
compactly supported `β₁, β₂`. The error terms of the functional-equation side are built from a base
kernel `Σ_c f(c) \bar Λ₁ Λ₂` (bounded by the large sieve, `bilBound_base`) by multiplying with side
factors (`bilBound_side`), finite sums, sums over `d` (`bilBound_tsum`) and integrals
(`bilBound_integral`).
-/

open Finset MeasureTheory
open scoped ComplexConjugate

namespace Young.Hybrid

variable {ι ι₁ ι₂ : Type*}

/-- Admissible coefficients: continuous with compact support. -/
def BetaOK (β : ι → ℝ → ℂ) : Prop := ∀ j, Continuous (β j) ∧ HasCompactSupport (β j)

/-- Admissible coefficients supported in `S`. -/
def BetaIn (S : Set ℝ) (β : ι → ℝ → ℂ) : Prop := BetaOK β ∧ ∀ j t, t ∉ S → β j t = 0

/-- `‖β‖ = (Σ_j ∫ |β_j|²)^{1/2}`. -/
noncomputable def bnrm (J : Finset ι) (β : ι → ℝ → ℂ) : ℝ := Real.sqrt (∑ j ∈ J, ∫ t, ‖β j t‖ ^ 2)















/-- The bilinear form `Σ_{j₁, j₂} ∫∫ \bar β₁ β₂ K`. -/
noncomputable def bilForm (J₁ : Finset ι₁) (J₂ : Finset ι₂) (K : ι₁ → ℝ → ι₂ → ℝ → ℂ)
    (β₁ : ι₁ → ℝ → ℂ) (β₂ : ι₂ → ℝ → ℂ) : ℂ :=
  ∑ j₁ ∈ J₁, ∑ j₂ ∈ J₂, ∫ t₁, ∫ t₂, conj (β₁ j₁ t₁) * β₂ j₂ t₂ * K j₁ t₁ j₂ t₂

/-- **Bilinear bound.** -/
def BilBound (J₁ : Finset ι₁) (J₂ : Finset ι₂) (S₁ S₂ : Set ℝ) (K : ι₁ → ℝ → ι₂ → ℝ → ℂ)
    (B : ℝ) : Prop :=
  ∀ β₁ β₂, BetaIn S₁ β₁ → BetaIn S₂ β₂ → ‖bilForm J₁ J₂ K β₁ β₂‖ ≤ B * bnrm J₁ β₁ * bnrm J₂ β₂

variable {J₁ : Finset ι₁} {J₂ : Finset ι₂} {S₁ S₂ : Set ℝ}











/-- Joint continuity of a kernel in `(t₁, t₂)`. -/
def KCont (K : ι₁ → ℝ → ι₂ → ℝ → ℂ) : Prop :=
  ∀ j₁ j₂, Continuous fun p : ℝ × ℝ ↦ K j₁ p.1 j₂ p.2















/-- The side sums `A(c) = Σ_j ∫ β_j(t) Λ_j(t, c) dt`. -/
noncomputable def sideSum {κ : Type*} (J : Finset ι) (β : ι → ℝ → ℂ) (Λ : ι → ℝ → κ → ℂ)
    (c : κ) : ℂ :=
  ∑ j ∈ J, ∫ t, β j t * Λ j t c

/-- **The side large sieve**: `Σ_{c ∈ P} |Σ_j ∫ β_j Λ_j(·, c)|² ≤ D ‖β‖²`. -/
def SideSieve {κ : Type*} (J : Finset ι) (S : Set ℝ) (Λ : ι → ℝ → κ → ℂ) (P : Finset κ) (D : ℝ) :
    Prop :=
  ∀ β, BetaIn S β → ∑ c ∈ P, ‖sideSum J β Λ c‖ ^ 2 ≤ D * bnrm J β ^ 2

















end Young.Hybrid


