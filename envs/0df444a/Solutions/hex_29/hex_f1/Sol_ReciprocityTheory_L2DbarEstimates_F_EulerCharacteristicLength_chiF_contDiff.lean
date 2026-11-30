-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.F.EulerCharacteristicLength.chiF_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:07:02.655435+00:00
-- url     : https://prove2.me/submissions/aee5b83b-e83f-4e6b-91bd-d493f18ffc5c

import Definitions.hex_a1.hex_c6.Def_ReciprocityTheory_L2DbarEstimates_Localization_PrimZeroOfNonpos
import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
open ReciprocityTheory.L2DbarEstimates.F.EulerCharacteristicLength
theorem _root_.solution (c : ℕ → ℝ) (a : ℝ) : ContDiff ℝ ∞ (chiF c a)  := by
  have hP : ContDiff ℝ ∞ P := by
    refine contDiff_infty_iff_deriv.mpr ?_
    have h : ∀ t, HasDerivAt P (expNegInvGlue t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right
        ((expNegInvGlue.contDiff (n := 0)).continuous.intervalIntegrable _ _)
        ((expNegInvGlue.contDiff (n := 0)).continuous.stronglyMeasurableAtFilter _ _)
        (expNegInvGlue.contDiff (n := 0)).continuous.continuousAt
    refine ⟨fun t => (h t).differentiableAt, ?_⟩
    rw [funext fun t => (h t).deriv]
    exact expNegInvGlue.contDiff
  have hsig : ContDiff ℝ ∞ sig := by
    refine contDiff_infty_iff_deriv.mpr ?_
    have h : ∀ t, HasDerivAt sig (P t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right
        (hP.continuous.intervalIntegrable _ _)
        (hP.continuous.stronglyMeasurableAtFilter _ _)
        hP.continuous.continuousAt
    refine ⟨fun t => (h t).differentiableAt, ?_⟩
    rw [funext fun t => (h t).deriv]
    exact hP
  have hP0 : ∀ t ≤ 0, P t = 0 := by
    intro t ht
    unfold P prim
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro x hx
      rw [Set.uIcc_of_ge ht] at hx
      exact expNegInvGlue.zero_of_nonpos hx.2
  have hs0 : ∀ t ≤ 0, sig t = 0 := by
    intro t ht
    unfold sig prim
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ))]
    · simp
    · intro x hx
      rw [Set.uIcc_of_ge ht] at hx
      exact hP0 x hx.2
  rw [contDiff_iff_contDiffAt]
  intro t0
  obtain ⟨M, hM⟩ := exists_nat_gt (t0 + 1 - a)
  have heq : chiF c a =ᶠ[nhds t0] fun t => ∑ k ∈ Finset.range M, c k * sig (t - (a + k)) := by
    filter_upwards [Iio_mem_nhds (show t0 < t0 + 1 by linarith)] with t ht
    unfold chiF
    refine tsum_eq_sum fun k hk => ?_
    have hk' : (M:ℝ) ≤ k := by exact_mod_cast not_lt.mp (fun h => hk (Finset.mem_range.mpr h))
    have ht' : t < t0 + 1 := ht
    rw [hs0 _ (by linarith), mul_zero]
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq
  exact (ContDiff.sum fun k _ => contDiff_const.mul (hsig.comp (contDiff_id.sub contDiff_const))).contDiffAt
