-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.gou_H_transform_continuous_below_barrier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:37:59.673844+00:00
-- url     : https://prove2.me/submissions/453cf09b-a7bc-4ffb-b08b-b23003cab760

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Topology Kyprianou.Ch08
set_option autoImplicit false

theorem solution (ψ : ℝ → ℝ) (r ν a : ℝ) (ha : HIsIntegrable ψ r ν a) :
    (∀ x ≤ a, HIsIntegrable ψ r ν x) ∧
    MonotoneOn (Htransform ψ r ν) (Iic a) ∧
    ContinuousOn (Htransform ψ r ν) (Iic a) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let A := fun u : ℝ => (1/r) * (∫ v in (0 : ℝ)..u, ψ v/v)
  let F (x u : ℝ) := Real.exp (x*u - A u) * u^(ν-1)
  have hI : Integrable (F a) μ := ha.2.2
  have hFac (x u : ℝ) : F x u = F a u * Real.exp ((x-a)*u) := by
    dsimp [F]
    rw [show x*u-A u = (a*u-A u) + (x-a)*u by ring, Real.exp_add]
    ring
  have hMeas (x : ℝ) : AEStronglyMeasurable (F x) μ := by
    rw [show F x = (fun u => F a u * Real.exp ((x-a)*u)) from funext (hFac x)]
    have hc : Continuous (fun u : ℝ => Real.exp ((x-a)*u)) := by fun_prop
    exact hI.aestronglyMeasurable.mul hc.measurable.aestronglyMeasurable
  have hn (x u : ℝ) (hu : 0 < u) : 0 ≤ F x u :=
    mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg hu.le _)
  have hle (x y u : ℝ) (hxy : x ≤ y) (hu : 0 < u) : F x u ≤ F y u :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_right hxy hu.le) _))
      (Real.rpow_nonneg hu.le _)
  have hPos : ∀ᵐ u ∂μ, 0 < u := ae_restrict_mem measurableSet_Ioi
  have hInts (x : ℝ) (hx : x ≤ a) : Integrable (F x) μ :=
    hI.mono_nonneg (hMeas x) (hPos.mono (hn x)) (hPos.mono (hle x a · hx ·))
  refine ⟨?_,?_,?_⟩
  · intro x hx
    exact ⟨ha.1,ha.2.1,hInts x hx⟩
  · intro x hx y hy hxy
    exact integral_mono_ae (hInts x hx) (hInts y hy)
      (hPos.mono fun u hu => hle x y u hxy hu)
  · intro x _
    change Tendsto (fun z : ℝ => ∫ u, F z u ∂μ) (𝓝[Iic a] x) (𝓝 (∫ u, F x u ∂μ))
    apply tendsto_integral_filter_of_dominated_convergence (F a)
    · exact Eventually.of_forall hMeas
    · have he : ∀ᶠ z : ℝ in 𝓝[Iic a] x, z ≤ a := self_mem_nhdsWithin
      filter_upwards [he] with z hz
      filter_upwards [hPos] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (hn z u hu)]
      exact hle z a u hz hu
    · exact hI
    · exact ae_of_all μ (fun u => by
        have hc : Continuous (fun z : ℝ => F z u) := by dsimp [F]; fun_prop
        exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
