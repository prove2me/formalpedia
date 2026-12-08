-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.positive_slope_at_origin_from_laplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:25:16.91463+00:00
-- url     : https://prove2.me/submissions/6a7d4581-a7a0-4532-a25d-c38700172ff6

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.Order.Field

open Set Filter MeasureTheory
open scoped Topology
set_option autoImplicit false

theorem solution (W d : ℝ → ℝ) (C T : ℝ)
    (hC : 0 < C) (hT : 1 ≤ T)
    (hzero : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hp : ∀ a > 0, 0 < W a)
    (hbound : ∀ a > 0, ∀ y > 0, W y ≤ W a * Real.exp ((d a / W a)*y))
    (hLap : ∀ θ ≥ T,
      IntegrableOn (fun y => Real.exp (-(θ*y)) * W y) (Ioi 0) ∧
      (C*θ^2)⁻¹ ≤ ∫ y in Ioi (0 : ℝ), Real.exp (-(θ*y)) * W y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ε ≤ d a := by
  let ε := (8*C)⁻¹
  have he : 0 < ε := by dsimp [ε]; positivity
  have hTp : 0 < T := by linarith
  refine ⟨ε,he,?_⟩
  have hth : 0 < 2 * ε / T := by positivity
  filter_upwards [self_mem_nhdsWithin,(tendsto_order.1 hzero).2 (2*ε/T) hth] with a ha hsmall
  have hw := hp a ha
  by_contra! hda
  let l : ℝ := ε / W a
  have hl : 0 < l := div_pos he hw
  have hTL : T ≤ 2*l := by
    have H := (lt_div_iff₀ hTp).1 hsmall
    rw [show 2*l = (2*ε)/W a by dsimp [l]; ring]
    apply (le_div_iff₀ hw).2
    linarith [mul_comm T (W a)]
  have hi := hLap (2*l) hTL
  have hI : IntegrableOn (fun y : ℝ => W a * Real.exp (-l*y)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hl) 0).const_mul _
  have hcomp (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) :
      Real.exp (-(2*l*y)) * W y ≤ W a * Real.exp (-l*y) := by
    have hy' : 0 < y := hy
    calc
      _ ≤ Real.exp (-(2*l*y)) * (W a * Real.exp ((d a/W a)*y)) :=
        mul_le_mul_of_nonneg_left (hbound a ha y hy') (Real.exp_pos _).le
      _ = W a * Real.exp (-(2*l*y)+(d a/W a)*y) := by rw [Real.exp_add]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hw.le
        have hδ := div_le_div_of_nonneg_right hda.le hw.le
        change d a/W a ≤ l at hδ
        nlinarith [mul_le_mul_of_nonneg_right hδ hy'.le]
  have hI' := setIntegral_mono_on hi.1 hI measurableSet_Ioi hcomp
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hl)] at hI'
  have hend : (C*(2*l)^2)⁻¹ ≤ W a / l := by
    apply hi.2.trans
    simpa [div_eq_mul_inv] using hI'
  have hh := (inv_le_iff_one_le_mul₀ (show 0 < C*(2*l)^2 by positivity)).1 hend
  have hlam : l * W a = ε := by dsimp [l]; exact div_mul_cancel₀ _ hw.ne'
  have hprod : (W a / l) * (C*(2*l)^2) = 4*C*ε := by
    rw [← hlam]
    field_simp <;> norm_num
    <;> ring
  have hc : 4*C*ε = 1/2 := by
    dsimp [ε]
    field_simp <;> norm_num
  have hlast : 1 ≤ (1/2 : ℝ) := by
    have J : 1 ≤ (W a / l) * (C*(2*l)^2) := by simpa [mul_comm] using hh
    simpa [hprod,hc] using J
  norm_num at hlast
