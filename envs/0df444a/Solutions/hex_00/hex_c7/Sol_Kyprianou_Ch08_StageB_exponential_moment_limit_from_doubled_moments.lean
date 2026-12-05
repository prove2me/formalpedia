-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.exponential_moment_limit_from_doubled_moments
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:27:06.075789+00:00
-- url     : https://prove2.me/submissions/4cb38f46-a3cf-42a6-831d-a1279429d323

import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.LiminfLimsup
import Theorems.hex_dc.hex_05.Thm_Kyprianou_Ch08_StageB_integral_limit_of_L2_bound_and_convergence_in_measure

open MeasureTheory Filter Set Topology
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} {G : Ω → ℝ}
    (hF : ∀ n, Measurable (F n)) (h : TendstoInMeasure P F atTop G)
    (v : ℝ) (B L : ℝ)
    (hSquare : ∀ n, Integrable (fun w => Real.exp ((2*v)*F n w)) P)
    (hSecond : Tendsto (fun n => ∫ w, Real.exp ((2*v)*F n w) ∂P) atTop (𝓝 B))
    (hFirst : Tendsto (fun n => ∫ w, Real.exp (v*F n w) ∂P) atTop (𝓝 L)) :
    Integrable (fun w => Real.exp (v*G w)) P ∧
      (∫ w, Real.exp (v*G w) ∂P) = L := by
  let j := fun x => Real.exp (v*x)
  let E := fun n w => j (F n w)
  let H := fun w => j (G w)
  have hj : Continuous j := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hE (n : ℕ) : AEStronglyMeasurable (E n) P :=
    (hj.measurable.comp (hF n)).aestronglyMeasurable
  have hConv : TendstoInMeasure P E atTop H := by
    apply (exists_seq_tendstoInMeasure_atTop_iff hE).2
    intro ns hns
    obtain ⟨m, hm, hlim⟩ := (h.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨m, hm, ?_⟩
    filter_upwards [hlim] with w hw
    exact hj.continuousAt.tendsto.comp hw
  obtain ⟨C₀, hC₀⟩ := hSecond.isBoundedUnder_le.bddAbove_range
  let C := max C₀ 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hCs : C ≤ C^2 := by
    have h1 : 1 ≤ C := le_max_right _ _
    nlinarith
  have hEq (n : ℕ) (w : Ω) : (E n w)^2 = Real.exp ((2*v)*F n w) := by
    dsimp only [E,j]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hNorm (n : ℕ) (w : Ω) :
      ‖E n w‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (Real.exp ((2*v)*F n w)) := by
    have hEn : 0 ≤ E n w := Real.exp_nonneg _
    rw [Real.enorm_eq_ofReal hEn]
    calc
      _ = ENNReal.ofReal (E n w) ^ (2 : ℕ) := by
        simpa only [Nat.cast_ofNat] using ENNReal.rpow_natCast (ENNReal.ofReal (E n w)) 2
      _ = ENNReal.ofReal ((E n w)^2) := (ENNReal.ofReal_pow hEn 2).symm
      _ = _ := congrArg ENNReal.ofReal (hEq n w)
  have hb (n : ℕ) : eLpNorm (E n) 2 P ≤ ENNReal.ofReal C := by
    have hBound := (hC₀ (mem_range_self n)).trans ((le_max_left _ _).trans hCs)
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp)]
    norm_num only [ENNReal.toReal_ofNat]
    simp_rw [hNorm n]
    rw [← ofReal_integral_eq_lintegral_ofReal (hSquare n)]
    · refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hBound) (by norm_num)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (p := (1/2:ℝ)) (sq_nonneg C) (by norm_num)]
      rw [← Real.rpow_natCast C 2, ← Real.rpow_mul hC.le]
      norm_num
    · exact Eventually.of_forall (fun _ => Real.exp_nonneg _)
  have hLim := Kyprianou.Ch08.StageB.integral_limit_of_L2_bound_and_convergence_in_measure
    P hE hConv C hC hb
  exact ⟨hLim.1, tendsto_nhds_unique hLim.2 hFirst⟩
