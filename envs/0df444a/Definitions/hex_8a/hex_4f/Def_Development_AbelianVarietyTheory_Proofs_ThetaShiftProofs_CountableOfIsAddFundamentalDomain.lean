-- Prove2me | Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T07:35:24.877554+00:00
-- url     : https://prove2.me/theorems/8a4ffeaf-7a72-42da-abd2-77047366c9fb
-- title:
--   Countable Of Is Add Fundamental Domain
-- statement:
--   Definitions and structural lemmas for Countable Of Is Add Fundamental Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
namespace TorusFourier
section Defs
variable {W W₁ : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W₁] [Module ℝ W₁]
def eNeg (χ : W →ₗ[ℝ] ℝ) (b : W) : ℂ := cexp (-(2 * Real.pi * I) * (χ b : ℂ))
def coeff [MeasurableSpace W] (μ : Measure W) (D : Set W) (f : W → ℂ) (χ : W →ₗ[ℝ] ℝ) : ℂ :=
  ⨍ b in D, f b * eNeg χ b ∂μ
def partialCoeff [MeasurableSpace W₁] (μ₁ : Measure W₁) (D₁ : Set W₁) (j : W₁ →ₗ[ℝ] W)
    (f : W → ℂ) (ν : W₁ →ₗ[ℝ] ℝ) (b : W) : ℂ :=
  coeff μ₁ D₁ (fun s => f (b + j s)) ν
def cubeCoeff {ι : Type*} [Fintype ι] (ω : ι → W) (f : W → ℂ) (χ : W →ₗ[ℝ] ℝ) : ℂ :=
  ∫ t in Set.pi Set.univ (fun _ : ι => Set.Icc (0 : ℝ) 1),
    f (∑ i, t i • ω i) * eNeg χ (∑ i, t i • ω i)
end Defs
section Domain
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
end Domain
section Lattice
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
end Lattice
section Partial
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [MeasurableSpace W₁] [BorelSpace W₁] {μ₁ : Measure W₁} [μ₁.IsAddHaarMeasure]
end Partial
end TorusFourier
end
end GlobalTheory


