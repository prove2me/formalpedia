-- Prove2me | solution 1 for subGaussian_process_centered
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:06:53.991292+00:00
-- url     : https://prove2.me/submissions/d05c9373-79f4-434f-bb10-810c316ea898

import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Order.OrderClosed
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Metric Filter
open scoped ENNReal BigOperators NNReal Topology
noncomputable section
universe u v
variable {Ω : Type u} [MeasurableSpace Ω] {A : Type v} [PseudoMetricSpace A]
theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    {A : Type*} [PseudoMetricSpace A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : A → Ω → ℝ} {σ : ℝ}
    (hX : IsSubGaussianProcess μ X σ) (s t : A)
    (hX_int_exp : ∀ l : ℝ, Integrable (fun ω => exp (l * (X s ω - X t ω))) μ) :
    ∫ ω, (X s ω - X t ω) ∂μ = 0 := by
  set Y := fun ω => X s ω - X t ω
  -- Establish that 0 is in interior of integrableExpSet
  have h_set_eq : integrableExpSet Y μ = Set.univ := by
    ext l
    simp only [integrableExpSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    exact hX_int_exp l
  have h_interior : (0 : ℝ) ∈ interior (integrableExpSet Y μ) := by
    rw [h_set_eq, interior_univ]
    exact Set.mem_univ _
  -- The MGF is differentiable with derivative involving the integral
  have h_hasderiv : HasDerivAt (mgf Y μ) (∫ ω, Y ω * exp (0 * Y ω) ∂μ) 0 :=
    hasDerivAt_mgf h_interior
  -- Simplify: Y * exp(0 * Y) = Y * 1 = Y
  have h_deriv_simp : (∫ ω, Y ω * exp (0 * Y ω) ∂μ) = ∫ ω, Y ω ∂μ := by
    congr 1; ext ω; simp
  rw [h_deriv_simp] at h_hasderiv
  -- The MGF bound gives us: mgf Y μ l ≤ exp(l² σ² d² / 2) for all l
  have h_mgf_bound : ∀ l : ℝ, mgf Y μ l ≤ exp (l^2 * σ^2 * (dist s t)^2 / 2) := hX s t
  set c := σ^2 * (dist s t)^2 / 2
  -- The key: (mgf Y μ) - (fun l => exp(l² c)) has a LOCAL MAXIMUM at 0
  -- because mgf Y μ l ≤ exp(l² c) for all l, and both equal 1 at l = 0
  have h_mgf_zero : mgf Y μ 0 = 1 := mgf_zero
  -- Define g(l) = mgf Y μ l - exp(l² c)
  set g := fun l => mgf Y μ l - exp (l^2 * c) with hg_def
  -- g has a local max at 0 because g(l) ≤ 0 for all l and g(0) = 0
  have hg_nonpos : ∀ l, g l ≤ 0 := fun l => by
    simp only [hg_def]
    have h := h_mgf_bound l
    have hc_eq : l^2 * σ^2 * dist s t ^ 2 / 2 = l^2 * c := by ring
    rw [hc_eq] at h
    linarith
  have hg_zero : g 0 = 0 := by simp [hg_def, h_mgf_zero]
  have h_local_max : IsLocalMax g 0 := by
    rw [IsLocalMax, IsMaxFilter]
    filter_upwards with l
    rw [hg_zero]
    exact hg_nonpos l
  -- The bound function exp(l² c) has derivative 0 at l = 0
  have h_bound_deriv : HasDerivAt (fun l => exp (l^2 * c)) 0 0 := by
    -- d/dl[exp(l² c)] at l=0 = exp(0) · (2·0·c) = 1 · 0 = 0
    have hinner : HasDerivAt (fun l : ℝ => l^2 * c) 0 0 := by
      have h1 := hasDerivAt_pow 2 (0 : ℝ)
      have h1' : HasDerivAt (fun l : ℝ => l^2) 0 0 := by simpa using h1
      have h2 := h1'.mul_const c
      simpa using h2
    have hexp : HasDerivAt exp 1 0 := by simpa using Real.hasDerivAt_exp 0
    have hinner_at_zero : (fun l : ℝ => l^2 * c) 0 = 0 := by simp
    have h := HasDerivAt.scomp_of_eq (0 : ℝ) hexp hinner hinner_at_zero.symm
    simp only [smul_eq_mul, mul_one] at h
    exact h
  -- g has derivative (∫ Y) - 0 = ∫ Y at 0
  have h_g_deriv : HasDerivAt g (∫ ω, Y ω ∂μ) 0 := by
    have := h_hasderiv.sub h_bound_deriv
    simp only [sub_zero] at this
    exact this
  -- By local max at 0, g'(0) = 0, hence ∫ Y = 0
  exact IsLocalMax.hasDerivAt_eq_zero h_local_max h_g_deriv
