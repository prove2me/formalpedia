-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.inverse_moment_of_small_ball
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:04:40.415163+00:00
-- url     : https://prove2.me/submissions/227dabc0-48d9-40df-b46e-baafa941b2e6

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
open MeasureTheory Set
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (R : Ω → ℝ) (hR : Measurable R) (hR0 : ∀ ω, 0 ≤ R ω)
    (d A : ℝ) (hd : 0 < d) (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → P {ω | R ω ≤ t / d} ≤ ENNReal.ofReal (A * t ^ (12 / 11 : ℝ))) :
    ∫⁻ ω, (ENNReal.ofReal (R ω))⁻¹ ∂P ≤ ENNReal.ofReal ((1 + 11 * A) * d) := by
  have h0 : P {ω | R ω = 0} = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    set t : ℝ := min 1 ((ε : ℝ) / (A + 1)) with ht
    have hε' : (0 : ℝ) < ε := hε
    have htpos : 0 < t := lt_min one_pos (div_pos hε' (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have hsub : {ω | R ω = 0} ⊆ {ω | R ω ≤ t / d} := fun ω hω => by
      simp only [Set.mem_ofPred_eq] at hω ⊢; rw [hω]; positivity
    calc P {ω | R ω = 0} ≤ P {ω | R ω ≤ t / d} := measure_mono hsub
      _ ≤ ENNReal.ofReal (A * t ^ (12/11:ℝ)) := h t htpos ht1
      _ ≤ 0 + ε := by
        rw [zero_add]
        have h1 : t ^ (12/11:ℝ) ≤ t := by
          calc t ^ (12/11:ℝ) ≤ t ^ (1:ℝ) :=
                Real.rpow_le_rpow_of_exponent_ge htpos ht1 (by norm_num)
            _ = t := Real.rpow_one t
        have h2 : A * t ≤ ε := by
          have : t ≤ ε / (A+1) := min_le_right _ _
          calc A * t ≤ (A+1) * t := by nlinarith
            _ ≤ (A+1) * (ε/(A+1)) := by apply mul_le_mul_of_nonneg_left this; linarith
            _ = ε := by field_simp
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.rpow_nonneg htpos.le (12/11:ℝ)])
  have hae : ∀ᵐ ω ∂P, (ENNReal.ofReal (R ω))⁻¹ = ENNReal.ofReal ((R ω)⁻¹) := by
    have : ∀ᵐ ω ∂P, R ω ≠ 0 := by
      rw [ae_iff]; simpa using h0
    filter_upwards [this] with ω hω
    rw [ENNReal.ofReal_inv_of_pos (lt_of_le_of_ne (hR0 ω) (Ne.symm hω))]
  rw [lintegral_congr_ae hae, lintegral_eq_lintegral_meas_lt P
    (Filter.Eventually.of_forall fun ω => inv_nonneg.mpr (hR0 ω)) hR.inv.aemeasurable,
    ← Ioc_union_Ioi_eq_Ioi hd.le, lintegral_union measurableSet_Ioi
      (Ioc_disjoint_Ioi le_rfl)]
  have hI1 : ∫⁻ y in Ioc 0 d, P {ω | y < (R ω)⁻¹} ≤ ENNReal.ofReal d := by
    calc ∫⁻ y in Ioc 0 d, P {ω | y < (R ω)⁻¹} ≤ ∫⁻ _ in Ioc 0 d, 1 :=
          lintegral_mono fun _ => prob_le_one
      _ = ENNReal.ofReal d := by simp
  have hmeas : Measurable fun y : ℝ => ENNReal.ofReal (A * (d / y) ^ (12/11:ℝ)) := by
    fun_prop
  have hI2 : ∫⁻ y in Ioi d, P {ω | y < (R ω)⁻¹} ≤
      ∫⁻ y in Ioi d, ENNReal.ofReal (A * (d / y) ^ (12/11:ℝ)) := by
    apply setLIntegral_mono hmeas
    intro y hy
    have hy0 : 0 < y := lt_trans hd hy
    have hsub : {ω | y < (R ω)⁻¹} ⊆ {ω | R ω ≤ (d / y) / d} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hRpos : 0 < R ω := by
        rcases (hR0 ω).lt_or_eq with h' | h'
        · exact h'
        · rw [← h', inv_zero] at hω; linarith
      have : R ω < y⁻¹ := (lt_inv_comm₀ hy0 hRpos).mp hω
      have e : d / y / d = y⁻¹ := by field_simp
      rw [e]; exact this.le
    exact (measure_mono hsub).trans (h _ (div_pos hd hy0) ((div_le_one hy0).mpr (le_of_lt hy)))
  have hcomp : ∫⁻ y in Ioi d, ENNReal.ofReal (A * (d / y) ^ (12/11:ℝ)) =
      ENNReal.ofReal (11 * A * d) := by
    have e : ∀ y ∈ Ioi d, ENNReal.ofReal (A * (d/y)^(12/11:ℝ)) =
        ENNReal.ofReal ((A * d^(12/11:ℝ)) * y^(-(12/11):ℝ)) := by
      intro y hy
      have hy0 : 0 < y := lt_trans hd hy
      rw [Real.div_rpow hd.le hy0.le, Real.rpow_neg hy0.le]; ring_nf
    rw [setLIntegral_congr_fun measurableSet_Ioi e, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hd]
      congr 1
      have hx : d ^ (12/11:ℝ) * d ^ (-(12/11:ℝ) + 1) = d := by
        rw [← Real.rpow_add hd]; norm_num
      have e2 : (-(12/11:ℝ) + 1) = -(1/11) := by norm_num
      calc A * d ^ (12 / 11:ℝ) * (-d ^ (-(12 / 11:ℝ) + 1) / (-(12 / 11:ℝ) + 1))
          = 11 * A * (d ^ (12/11:ℝ) * d ^ (-(12/11:ℝ) + 1)) := by
            rw [e2]; ring
        _ = 11 * A * d := by rw [hx]
    · exact (integrableOn_Ioi_rpow_of_lt (by norm_num) hd).const_mul _
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => ?_
      have hy0 : 0 < y := lt_trans hd hy
      positivity
  calc _ ≤ ENNReal.ofReal d + ENNReal.ofReal (11 * A * d) := add_le_add hI1 (hI2.trans hcomp.le)
    _ = ENNReal.ofReal ((1 + 11 * A) * d) := by
      rw [← ENNReal.ofReal_add hd.le (by positivity)]; ring_nf
