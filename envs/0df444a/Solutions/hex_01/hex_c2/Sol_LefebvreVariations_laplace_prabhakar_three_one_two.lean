-- Prove2me | solution 1 for LefebvreVariations.laplace_prabhakar_three_one_two
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-01T22:07:10.749853+00:00
-- url     : https://prove2.me/submissions/a59112ad-91be-4aeb-98e8-ebbb846aec70

import Mathlib
import Definitions.hex_93.hex_63.Def_FractionalCalc_rlIntegral
import Definitions.hex_f2.hex_24.Def_FractionalCalc_caputoDeriv
import Definitions.hex_70.hex_17.Def_FractionalCalc_rlDeriv
import Definitions.hex_0f.hex_c5.Def_FractionalCalc_mittagLeffler
import Definitions.hex_9d.hex_ab.Def_QueueingFundamentals_Transient_laplace


open MeasureTheory Set QueueingFundamentals.Transient

namespace LP312

lemma hasSum_succ_mul_geom (r : ℂ) (h : ‖r‖ < 1) :
    HasSum (fun n : ℕ => ((n : ℂ) + 1) * r ^ n) (1 / (1 - r) ^ 2) := by
  have h1 : (1 : ℂ) - r ≠ 0 := by
    intro h0
    have : r = 1 := by linear_combination -h0
    simp [this] at h
  have := (hasSum_coe_mul_geometric_of_norm_lt_one h).add (hasSum_geometric_of_norm_lt_one h)
  have e : (fun n : ℕ => ((n : ℂ) + 1) * r ^ n) = fun n : ℕ => (n : ℂ) * r ^ n + r ^ n := by
    funext n; ring
  rw [e, show (1 : ℂ) / (1 - r) ^ 2 = r / (1 - r) ^ 2 + (1 - r)⁻¹ by field_simp; ring]
  exact this

lemma summable_succ_mul_geom_real (r : ℝ) (h0 : 0 ≤ r) (h : r < 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) := by
  have h' : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg h0]
  have := (hasSum_coe_mul_geometric_of_norm_lt_one h').summable.add
    (summable_geometric_of_norm_lt_one h')
  have e : (fun n : ℕ => ((n : ℝ) + 1) * r ^ n) = fun n : ℕ => (n : ℝ) * r ^ n + r ^ n := by
    funext n; ring
  rw [e]; exact this

lemma integrable_moment (s : ℂ) (hs : 0 < s.re) (n : ℕ) :
    IntegrableOn (fun t : ℝ => Complex.exp (-s * t) * (t : ℂ) ^ n) (Ioi 0) := by
  have hb := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := s.re)
    (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) one_pos hs
  refine Integrable.mono' hb ?_ ?_
  · exact (Continuous.aestronglyMeasurable (by fun_prop))
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall ?_)
    intro t ht
    simp only [mem_Ioi] at ht
    rw [norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht, Real.rpow_one, Real.rpow_natCast]
    have : (-s * (t : ℂ)).re = -s.re * t := by simp
    rw [this, mul_comm]

lemma integral_norm_moment (s : ℂ) (hs : 0 < s.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), ‖Complex.exp (-s * t) * (t : ℂ) ^ n‖ =
      (n.factorial : ℝ) / s.re ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := s.re)
    (by positivity) hs
  rw [Real.Gamma_nat_eq_factorial, show (n : ℝ) + 1 - 1 = n by ring, ← Nat.cast_succ,
    Real.rpow_natCast] at h
  rw [div_eq_mul_inv, mul_comm, ← inv_pow, ← one_div, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  simp only [mem_Ioi] at ht
  rw [norm_mul, Complex.norm_exp, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht, Real.rpow_natCast]
  have : (-s * (t : ℂ)).re = -(s.re * t) := by simp
  rw [this, mul_comm]

lemma moment (s : ℂ) (hs : 0 < s.re) (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (t : ℂ) ^ n =
      (n.factorial : ℂ) / s ^ (n + 1) := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  induction n with
  | zero =>
    have h := integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    rw [h]
    simp
  | succ n ih =>
    have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => (t : ℂ) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (x : ℂ) ^ n) x := by
      intro x _
      have := (hasDerivAt_pow (n + 1) (x : ℂ)).comp_ofReal
      simpa using this
    have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => -Complex.exp (-s * t) / s)
        (Complex.exp (-s * x)) x := by
      intro x _
      have := ((((hasDerivAt_id (x : ℂ)).const_mul (-s)).cexp).neg.div_const s).comp_ofReal
      convert this using 1
      · funext y; simp only [id, Pi.neg_apply]
      · simp only [id]; field_simp
    have hint1 : IntegrableOn ((fun t : ℝ => (t : ℂ) ^ (n + 1)) * fun t : ℝ => Complex.exp (-s * t))
        (Ioi 0) := by
      refine (integrable_moment s hs (n + 1)).congr_fun (fun t _ => ?_) measurableSet_Ioi
      simp [mul_comm]
    have hint2 : IntegrableOn ((fun t : ℝ => ((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n) *
        fun t : ℝ => -Complex.exp (-s * t) / s) (Ioi 0) := by
      refine IntegrableOn.congr_fun (show IntegrableOn (fun x : ℝ => -((n + 1 : ℕ) : ℂ) / s *
          (Complex.exp (-s * x) * (x : ℂ) ^ n)) (Ioi 0) volume from
        (integrable_moment s hs n).const_mul (-((n + 1 : ℕ) : ℂ) / s)) (fun t _ => ?_)
        measurableSet_Ioi
      simp only [Pi.mul_apply]
      ring
    have hc : Continuous ((fun t : ℝ => (t : ℂ) ^ (n + 1)) *
        fun t : ℝ => -Complex.exp (-s * t) / s) := by
      fun_prop
    have hlim0 : Filter.Tendsto ((fun t : ℝ => (t : ℂ) ^ (n + 1)) *
        fun t : ℝ => -Complex.exp (-s * t) / s) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    have hliminf : Filter.Tendsto ((fun t : ℝ => (t : ℂ) ^ (n + 1)) *
        fun t : ℝ => -Complex.exp (-s * t) / s) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n + 1 : ℕ) : ℝ) s.re hs).div_const
        ‖s‖
      rw [zero_div] at hl
      refine hl.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with t ht
      rw [Real.rpow_natCast]
      simp only [Pi.mul_apply, norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_exp,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      simp
      ring
    have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hv hint1 hint2 hlim0 hliminf
    calc ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (t : ℂ) ^ (n + 1)
        = ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (n + 1) * Complex.exp (-s * t) := by
          congr 1; funext t; ring
      _ = 0 - 0 - ∫ t in Ioi (0 : ℝ), ((n + 1 : ℕ) : ℂ) * (t : ℂ) ^ n *
            (-Complex.exp (-s * t) / s) := key
      _ = (((n + 1 : ℕ) : ℂ) / s) * ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (t : ℂ) ^ n := by
          rw [← integral_const_mul, sub_zero, zero_sub, ← integral_neg]
          congr 1; funext t; ring
      _ = _ := by
          rw [ih, Nat.factorial_succ]
          push_cast
          field_simp
          ring

lemma prod_two_add (k : ℕ) :
    ∏ j ∈ Finset.range k, ((2 : ℝ) + j) = ((k + 1).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]
    push_cast; ring

end LP312

theorem solution (c : ℝ) (s : ℂ) (hs : |c| ^ (1 / (3 : ℝ)) < s.re) :
    laplace (fun t => t ^ ((1 : ℝ) - 1) * FractionalCalc.prabhakar 3 1 2 (-c * t ^ (3 : ℝ))) s =
      s ^ ((3 : ℝ) * 2 - 1 : ℂ) / (s ^ ((3 : ℝ) : ℂ) + c) ^ ((2 : ℝ) : ℂ) := by
  have hσ : 0 < s.re := lt_of_le_of_lt (by positivity) hs
  have hc3 : |c| < s.re ^ 3 := by
    have h1 : (|c| ^ (1 / (3 : ℝ))) ^ 3 = |c| := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c)]; norm_num
    rw [← h1]; exact pow_lt_pow_left₀ hs (by positivity) (by norm_num)
  have hsn : s.re ≤ ‖s‖ := Complex.re_le_norm s
  have hs0 : s ≠ 0 := fun h => by simp [h] at hσ
  have hz : ‖((-c : ℝ) : ℂ) / s ^ 3‖ < 1 := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      div_lt_one (by positivity)]
    calc |c| < s.re ^ 3 := hc3
      _ ≤ ‖s‖ ^ 3 := pow_le_pow_left₀ hσ.le hsn 3
  set a : ℕ → ℂ := fun k => ((k + 1 : ℕ) : ℂ) * ((-c : ℝ) : ℂ) ^ k / ((3 * k).factorial : ℂ)
    with ha
  set F : ℕ → ℝ → ℂ := fun k t => a k * (Complex.exp (-s * t) * (t : ℂ) ^ (3 * k)) with hF
  have hint : ∀ k, Integrable (F k) (volume.restrict (Ioi 0)) := fun k =>
    (LP312.integrable_moment s hσ (3 * k)).const_mul (a k)
  have hnorm : ∀ k, ∫ t in Ioi (0 : ℝ), ‖F k t‖ =
      (1 / s.re) * (((k : ℝ) + 1) * (|c| / s.re ^ 3) ^ k) := by
    intro k
    have hn : ∀ t, ‖F k t‖ = ‖a k‖ * ‖Complex.exp (-s * t) * (t : ℂ) ^ (3 * k)‖ :=
      fun t => norm_mul _ _
    simp_rw [hn]
    rw [integral_const_mul, LP312.integral_norm_moment s hσ]
    simp only [ha, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_neg]
    rw [div_pow, ← pow_mul]
    have : ((3 * k).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  have hsum : Summable (fun k => ∫ t in Ioi (0 : ℝ), ‖F k t‖) := by
    simp_rw [hnorm]
    exact (LP312.summable_succ_mul_geom_real (|c| / s.re ^ 3) (by positivity)
      ((div_lt_one (by positivity)).mpr hc3)).mul_left _
  have hlap : laplace (fun t => t ^ ((1 : ℝ) - 1) *
      FractionalCalc.prabhakar 3 1 2 (-c * t ^ (3 : ℝ))) s =
      ∫ t in Ioi (0 : ℝ), ∑' k, F k t := by
    unfold laplace
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [mem_Ioi] at ht
    simp only [sub_self, Real.rpow_zero, one_mul, FractionalCalc.prabhakar]
    rw [Complex.ofReal_tsum, ← tsum_mul_left]
    congr 1; funext k
    have h3 : t ^ (3 : ℝ) = t ^ 3 := by exact_mod_cast Real.rpow_natCast t 3
    have hg : Real.Gamma (3 * (k : ℝ) + 1) = ((3 * k).factorial : ℝ) := by
      rw [show (3 : ℝ) * k = ((3 * k : ℕ) : ℝ) by push_cast; ring, Real.Gamma_nat_eq_factorial]
    rw [h3, hg, LP312.prod_two_add, Nat.factorial_succ]
    simp only [hF, ha]
    have : ((3 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp
    ring
  have hval : ∀ k, ∫ t in Ioi (0 : ℝ), F k t =
      (1 / s) * (((k : ℂ) + 1) * (((-c : ℝ) : ℂ) / s ^ 3) ^ k) := by
    intro k
    simp only [hF]
    rw [integral_const_mul, LP312.moment s hσ]
    simp only [ha]
    rw [div_pow, ← pow_mul]
    have : ((3 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp
    ring
  rw [hlap, ← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [hval]
  rw [tsum_mul_left, (LP312.hasSum_succ_mul_geom _ hz).tsum_eq]
  have e1 : ((3 : ℝ) : ℂ) * 2 - 1 = ((5 : ℕ) : ℂ) := by push_cast; norm_num
  have e2 : ((3 : ℝ) : ℂ) = ((3 : ℕ) : ℂ) := by push_cast; rfl
  have e3 : ((2 : ℝ) : ℂ) = ((2 : ℕ) : ℂ) := by push_cast; rfl
  rw [e1, e2, e3, Complex.cpow_natCast, Complex.cpow_natCast, Complex.cpow_natCast]
  have hs3 : s ^ 3 + c ≠ 0 := by
    intro h
    have : ‖s ^ 3‖ = ‖(c : ℂ)‖ := by rw [show s ^ 3 = -(c : ℂ) by linear_combination h, norm_neg]
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs] at this
    have : s.re ^ 3 ≤ ‖s‖ ^ 3 := pow_le_pow_left₀ hσ.le hsn 3
    linarith
  have hs3' : s ^ 3 ≠ 0 := pow_ne_zero 3 hs0
  have h1 : 1 - ((-c : ℝ) : ℂ) / s ^ 3 = (s ^ 3 + c) / s ^ 3 := by
    push_cast; field_simp; ring
  rw [h1]
  field_simp
