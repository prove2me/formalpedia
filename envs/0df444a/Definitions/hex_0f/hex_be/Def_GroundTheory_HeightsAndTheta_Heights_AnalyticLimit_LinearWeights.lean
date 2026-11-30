-- Prove2me | Definitions.hex_0f.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_LinearWeights
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_LinearWeights
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:44:51.408968+00:00
-- url     : https://prove2.me/theorems/0fbe3b23-7c3e-4ec0-9715-88364878108c
-- title:
--   Linear Weights
-- statement:
--   Definitions and structural lemmas for Linear Weights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/LinearWeights.lean

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_86.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_KaehlerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
section Linear
variable {D : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas D X}
def Family.weight (F : Family A) {Λ : Type*} [AddCommGroup Λ] [Module ℝ Λ]
    (φ₀ φc : Λ →ₗ[ℝ] (X → ℝ)) (c : Λ →ₗ[ℝ] (Fin F.m → ℝ)) (t : ℝ) (lam : Λ) : X → ℝ :=
  fun x => φ₀ lam x + ∑ i, c lam i * (F.sys i).ph t x + φc lam x
end Linear
section Currents
variable {D : ℕ} {X : Type} [TopologicalSpace X]
end Currents
def LinearWeights.Statement : Prop :=
  (∀ {D : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas D X) (F : Family A)
      (Λ : Type) [AddCommGroup Λ] [Module ℝ Λ] (φ₀ φc : Λ →ₗ[ℝ] (X → ℝ))
      (c : Λ →ₗ[ℝ] (Fin F.m → ℝ)) (t : ℝ),
      IsLinearMap ℝ (F.weight φ₀ φc c t) ∧
        ∀ x y : X, IsLinearMap ℝ fun lam => (F.chernForm (c lam) t).φ x y) ∧
  ∀ {D : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas D X) (R : RegChartData A)
    (S : System R), (∀ x ∈ R.Yo, Real.exp 1 ≤ R.r x) →
    ∃ (Om : KaehlerForm A) (C₁ : ℝ), ∀ t, 0 < t → S.ell₀ ≤ ell t → errE S.C t ≤ 1 →
      IsSmoothPotForm A R.Yo R.r Om C₁ (thetaOmega R) (S.uT t)
section Inhabitants
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (projLineChartData)
end Inhabitants
end
end GroundTheory.Heights₂.Heights.AnalyticLimit


