-- Prove2me | Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
-- name    : SLT_SubGaussian
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:49:23.370844+00:00
-- url     : https://prove2.me/theorems/fc003076-adfd-5e6f-93a6-f9b91b5708c8
-- title:
--   Sub Gaussian
-- statement:
--   Definitions and structural lemmas for Sub Gaussian, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/SubGaussian.lean

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
def IsSubGaussian {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (σ_sq : ℝ)
    (μ : Measure Ω) : Prop :=
  ∃ h : 0 ≤ σ_sq, HasSubgaussianMGF X ⟨σ_sq, h⟩ μ
def HasSubGaussianPsi2Bound {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : Measure Ω) (K : ℝ) : Prop :=
  0 < K ∧ HasSubgaussianMGF X ⟨K ^ 2, sq_nonneg K⟩ μ
def subGaussianPsi2Norm {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : Measure Ω) : ℝ :=
  sInf {K : ℝ | HasSubGaussianPsi2Bound X μ K}
def HasFiniteSubGaussianPsi2Norm {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : Measure Ω) : Prop :=
  ∃ K : ℝ, HasSubGaussianPsi2Bound X μ K
def maxSubGaussianPsi2Norm {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (X : Fin n → Ω → ℝ) (μ : Measure Ω) : ℝ := by
  classical
  exact if h : (Finset.univ : Finset (Fin n)).Nonempty then
    (Finset.univ : Finset (Fin n)).sup' h fun i => subGaussianPsi2Norm (X i) μ
  else 0
def IsSubGaussianProcess (μ : Measure Ω) (X : A → Ω → ℝ) (σ : ℝ) : Prop :=
  ∀ s t : A, ∀ l : ℝ, μ[fun ω => exp (l * (X s ω - X t ω))] ≤
    exp (l^2 * σ^2 * (dist s t)^2 / 2)
def IsSubGaussianProcess' (μ : Measure Ω) (X : A → Ω → ℝ) (σ : ℝ) : Prop :=
  ∀ s t : A, ∀ l : ℝ, mgf (fun ω => X s ω - X t ω) μ l ≤
    exp (l^2 * σ^2 * (dist s t)^2 / 2)
end


