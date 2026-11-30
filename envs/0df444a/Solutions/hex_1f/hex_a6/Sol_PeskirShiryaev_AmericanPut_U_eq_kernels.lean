-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.U_eq_kernels
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:15:36.412009+00:00
-- url     : https://prove2.me/submissions/e23b7c17-1219-4089-a9f4-4979cd22d7b7

import Theorems.hex_b1.hex_2f.Thm_PeskirShiryaev_AmericanPut_stock_cdf

open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut
open scoped NNReal ENNReal

theorem uek_stock_meas {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (x : ℝ) (s : ℝ≥0) :
    Measurable (M.stock x s) := by
  unfold Model.stock
  have := (M.measurable s).measurable
  fun_prop

theorem uek_cdf {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (u x y : ℝ)
    (hu : 0 ≤ u) (hx : 0 ≤ x) :
    (M.P {ω | M.stock x u.toNNReal ω ≤ y}).toReal = M.transitionCDF u x y := by
  rcases hu.lt_or_eq with hu | rfl
  · exact PeskirShiryaev.AmericanPut.stock_cdf M u x y hu hx
  · have := M.probability
    have hS : MeasurableSet {ω | M.stock x (0 : ℝ).toNNReal ω ≤ y} :=
      measurableSet_le (uek_stock_meas M x _) measurable_const
    rw [← measureReal_def, ← integral_indicator_one hS]
    have hae := M.brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero
    rw [integral_congr_ae (g := fun _ => if x ≤ y then (1 : ℝ) else 0)]
    · unfold Model.transitionCDF
      simp
    · filter_upwards [hae] with ω hω
      simp [Set.indicator, Model.stock, hω]

theorem uek_layer {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (u x : ℝ)
    (hu : 0 ≤ u) (hx : 0 ≤ x) :
    ∫ ω, M.payoff (M.stock x u.toNNReal ω) ∂M.P =
      ∫ z in (0 : ℝ)..M.K, M.transitionCDF u x (M.K - z) := by
  have := M.probability
  set X := M.stock x u.toNNReal with hXdef
  have hX : Measurable X := uek_stock_meas M x _
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => mul_nonneg hx (Real.exp_pos _).le
  set S : Set (Ω × ℝ) := {p | X p.1 ≤ M.K - p.2} with hSdef
  have hS : MeasurableSet S :=
    measurableSet_le (hX.comp measurable_fst) (measurable_const.sub measurable_snd)
  set f : Ω → ℝ → ℝ := fun ω z => S.indicator 1 (ω, z) with hf
  have hint : Integrable (Function.uncurry f)
      (M.P.prod (volume.restrict (Set.Ioc 0 M.K))) := by
    have : Function.uncurry f = S.indicator 1 := by
      ext p; rfl
    rw [this]
    exact (integrable_const (1 : ℝ)).indicator hS
  have hswap := integral_integral_swap hint
  rw [intervalIntegral.integral_of_le M.K_pos.le]
  have hL : ∀ ω, ∫ z in Set.Ioc 0 M.K, f ω z = M.payoff (X ω) := by
    intro ω
    have e : (fun z => f ω z) = (Set.Iic (M.K - X ω)).indicator 1 := by
      ext z; simp [hf, hSdef, Set.indicator, le_sub_comm]
    rw [e, integral_indicator_one measurableSet_Iic, measureReal_restrict_apply measurableSet_Iic,
      Set.Iic_inter_Ioc_of_le (by linarith [hX0 ω]), Real.volume_real_Ioc]
    unfold Model.payoff
    simp
  have hR : ∀ z, ∫ ω, f ω z ∂M.P = M.transitionCDF u x (M.K - z) := by
    intro z
    have hT : MeasurableSet {ω | X ω ≤ M.K - z} := measurableSet_le hX measurable_const
    have e : (fun ω => f ω z) = {ω | X ω ≤ M.K - z}.indicator 1 := by
      ext ω; simp [hf, hSdef, Set.indicator]
    rw [e, integral_indicator_one hT, measureReal_def]
    exact uek_cdf M u x (M.K - z) hu hx
  simp_rw [hL, hR] at hswap
  exact hswap

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (c : ℝ → ℝ) (t x : ℝ)
    (ht : t ≤ M.T) (hx : 0 ≤ x) :
    M.U c t x = M.european t x + M.premium c t x := by
  have hh : 0 ≤ M.T - t := sub_nonneg.mpr ht
  unfold Model.U Model.european Model.premium
  rw [uek_layer M (M.T - t) x hh hx]
  congr 2
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le hh] at hu
  simp only
  rw [uek_cdf M u x _ hu.1 hx]
