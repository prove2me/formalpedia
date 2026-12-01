-- Prove2me | Definitions.hex_34.hex_44.Def_CollatzR49CutoffScalarCompilerProbe
-- name    : CollatzR49CutoffScalarCompilerProbe
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-30T16:37:35.450169+00:00
-- url     : https://prove2.me/theorems/3444e5cf-e12e-58e7-b9b2-00cbe980e491
-- title:
--   Exact scalar inequalities at both signed run-count cutoff points
-- statement:
--   Small directed logarithmic certificates prove both scalar endpoints and monotonicity propagates each through its signed region.
-- source:
--   https://github.com/xiangyazi24/ask-gpt-git/blob/6a0a482d4ecdc04261b8151636710bf57c1296cc/drops/Q17091-47411441.md

import Definitions.hex_3d.hex_cc.Def_CollatzR49ClockCompilerProbe
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

open scoped BigOperators

namespace CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

noncomputable def cutoffLeft (p r : ℝ) : ℝ :=
  (11*p/3143) * Real.exp (-(kappa*r))

noncomputable def F (p r : ℝ) : ℝ :=
  cutoffLeft p r - 101 - 75*log2 p - log2 (35*r/695)

noncomputable def cutoffSeries (z : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => cutoffSeries z n + z^(2*n+1)/(2*n+1)

theorem cutoffSeries_sum (z : ℝ) (n : ℕ) :
    cutoffSeries z n = ∑ i ∈ Finset.range n, z^(2*i+1)/(2*i+1) := by
  induction n with
  | zero => simp [cutoffSeries]
  | succ n ih =>
    rw [cutoffSeries, Finset.sum_range_succ, ih]

noncomputable def cutoffLogLo (z : ℝ) (n : ℕ) : ℝ :=
  2*cutoffSeries z n

noncomputable def cutoffLogHi (z : ℝ) (n : ℕ) : ℝ :=
  2*(cutoffSeries z n + z^(2*n+1)/(1-z^2))

theorem cutoff_log_bounds (z x : ℝ) (n : ℕ)
    (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hx : (1+z)/(1-z) = x) :
    cutoffLogLo z n ≤ Real.log x ∧ Real.log x ≤ cutoffLogHi z n := by
  have hlo := Real.sum_range_le_log_div hz0 hz1 n
  have hhi := Real.log_div_le_sum_range_add hz0 hz1 n
  rw [hx, ← cutoffSeries_sum z n] at hlo hhi
  constructor
  · unfold cutoffLogLo
    linarith only [hlo]
  · unfold cutoffLogHi
    linarith only [hhi]

theorem cutoff_log_upper_cert (z x b : ℝ) (n : ℕ)
    (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hx : (1+z)/(1-z) = x)
    (hcert : cutoffLogHi z n < b) : Real.log x < b :=
  (cutoff_log_bounds z x n hz0 hz1 hx).2.trans_lt hcert

theorem cutoff_log_two_pos : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

theorem cutoff_log_two_bounds :
    (693147180559:ℝ)/1000000000000 < Real.log 2 ∧
    Real.log 2 < (693147180560:ℝ)/1000000000000 := by
  have h := cutoff_log_bounds (1/3) 2 14
    (by norm_num) (by norm_num) (by norm_num)
  constructor
  · exact (show (693147180559:ℝ)/1000000000000 < cutoffLogLo (1/3) 14 by
      norm_num [cutoffLogLo, cutoffSeries]).trans_le h.1
  · exact h.2.trans_lt (show cutoffLogHi (1/3) 14 <
        (693147180560:ℝ)/1000000000000 by
      norm_num [cutoffLogHi, cutoffSeries])

theorem cutoff_log_three_halves_bounds :
    (405465108107:ℝ)/1000000000000 < Real.log (3/2) ∧
    Real.log (3/2) < (405465108109:ℝ)/1000000000000 := by
  have h := cutoff_log_bounds (1/5) (3/2) 10
    (by norm_num) (by norm_num) (by norm_num)
  constructor
  · exact (show (405465108107:ℝ)/1000000000000 < cutoffLogLo (1/5) 10 by
      norm_num [cutoffLogLo, cutoffSeries]).trans_le h.1
  · exact h.2.trans_lt (show cutoffLogHi (1/5) 10 <
        (405465108109:ℝ)/1000000000000 by
      norm_num [cutoffLogHi, cutoffSeries])

theorem cutoff_log_three_bounds :
    (1098612288666:ℝ)/1000000000000 < Real.log 3 ∧
    Real.log 3 < (1098612288669:ℝ)/1000000000000 := by
  have he : Real.log 3 = Real.log 2 + Real.log (3/2) := by
    calc
      Real.log 3 = Real.log (2*(3/2)) := by norm_num
      _ = _ := Real.log_mul (by norm_num) (by norm_num)
  rw [he]
  obtain ⟨h2l,h2u⟩ := cutoff_log_two_bounds
  obtain ⟨h3l,h3u⟩ := cutoff_log_three_halves_bounds
  constructor
  · linarith only [h2l,h3l]
  · linarith only [h2u,h3u]

theorem cutoff_log_two_signed_lower :
    (69314718055:ℝ)/100000000000 < Real.log 2 := by
  linarith only [cutoff_log_two_bounds.1]

theorem cutoff_ratios :
    (1 < rhoU ∧ rhoU < (100861250047:ℝ)/100000000000) ∧
    (1 < rhoV ∧ rhoV < (100948760573:ℝ)/100000000000) := by
  have h2 := cutoff_log_two_pos
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨h2l,h2u⟩ := cutoff_log_two_bounds
  obtain ⟨h3l,h3u⟩ := cutoff_log_three_bounds
  have hUeq : rhoU = (7*Real.log 3)/(11*Real.log 2) := by
    unfold rhoU log2
    field_simp [h2.ne'] <;> ring
  have hVeq : rhoV = (16*Real.log 2)/(10*Real.log 3) := by
    unfold rhoV log2
    field_simp [h2.ne',h3.ne'] <;> ring
  have hdU : 0 < 11*Real.log 2 := by positivity
  have hdV : 0 < 10*Real.log 3 := by positivity
  constructor
  · rw [hUeq]
    constructor
    · apply (lt_div_iff₀ hdU).2
      linarith only [h3l,h2u]
    · apply (div_lt_iff₀ hdU).2
      linarith only [h3u,h2l]
  · rw [hVeq]
    constructor
    · apply (lt_div_iff₀ hdV).2
      linarith only [h2l,h3u]
    · apply (div_lt_iff₀ hdV).2
      linarith only [h2u,h3l]

theorem cutoff_log_ratio_bounds :
    (0 < Real.log rhoU ∧ Real.log rhoU < (85756245:ℝ)/10000000000) ∧
    (0 < Real.log rhoV ∧ Real.log rhoV < (94428811:ℝ)/10000000000) := by
  obtain ⟨⟨hU1,hU⟩,⟨hV1,hV⟩⟩ := cutoff_ratios
  have hUpos : 0 < rhoU := zero_lt_one.trans hU1
  have hVpos : 0 < rhoV := zero_lt_one.trans hV1
  have hu : Real.log ((100861250047:ℝ)/100000000000) <
      (85756245:ℝ)/10000000000 := by
    apply cutoff_log_upper_cert (861250047/200861250047)
      (100861250047/100000000000) (85756245/10000000000) 2
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [cutoffLogHi, cutoffSeries]
  have hv : Real.log ((100948760573:ℝ)/100000000000) <
      (94428811:ℝ)/10000000000 := by
    apply cutoff_log_upper_cert (948760573/200948760573)
      (100948760573/100000000000) (94428811/10000000000) 2
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [cutoffLogHi, cutoffSeries]
  exact ⟨⟨Real.log_pos hU1,(Real.log_lt_log hUpos hU).trans hu⟩,
    ⟨Real.log_pos hV1,(Real.log_lt_log hVpos hV).trans hv⟩⟩

theorem cutoff_harmonic_mono {u v U V : ℝ}
    (hu : 0 < u) (hv : 0 < v) (huU : u ≤ U) (hvV : v ≤ V) :
    u*v/(u+v) ≤ U*V/(U+V) := by
  have hU : 0 < U := hu.trans_le huU
  have hV : 0 < V := hv.trans_le hvV
  calc
    u*v/(u+v) ≤ U*v/(U+v) := by
      apply (div_le_div_iff₀ (add_pos hu hv) (add_pos hU hv)).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr huU) (sq_nonneg v)]
    _ ≤ U*V/(U+V) := by
      apply (div_le_div_iff₀ (add_pos hU hv) (add_pos hU hV)).2
      nlinarith only [mul_nonneg (sub_nonneg.mpr hvV) (sq_nonneg U)]

theorem cutoff_kappa_bounds :
    0 < kappa ∧ kappa < (4494191:ℝ)/1000000000 := by
  obtain ⟨⟨hu,huU⟩,⟨hv,hvV⟩⟩ := cutoff_log_ratio_bounds
  constructor
  · unfold kappa
    exact div_pos (mul_pos hu hv) (add_pos hu hv)
  · unfold kappa
    calc
      _ ≤ ((85756245:ℝ)/10000000000)*((94428811:ℝ)/10000000000) /
          ((85756245:ℝ)/10000000000+(94428811:ℝ)/10000000000) :=
        cutoff_harmonic_mono hu hv huU.le hvV.le
      _ < (4494191:ℝ)/1000000000 := by norm_num

theorem cutoff_log_pow_two_mul (m : ℕ) (x : ℝ) (hx : 0 < x) :
    Real.log ((2:ℝ)^m*x) = (m:ℝ)*Real.log 2 + Real.log x := by
  rw [Real.log_mul (by positivity) hx.ne', Real.log_pow]

theorem cutoff_log_coeff_lower :
    -(5655038:ℝ)/1000000 < Real.log (11/3143) := by
  have hc : Real.log ((3143:ℝ)/2816) < (1098604:ℝ)/10000000 := by
    apply cutoff_log_upper_cert (327/5959) (3143/2816)
      (1098604/10000000) 3 (by norm_num) (by norm_num) (by norm_num)
    norm_num [cutoffLogHi, cutoffSeries]
  have he : (3143:ℝ)/11 = (2:ℝ)^8*(3143/2816) := by norm_num
  have hh : Real.log ((3143:ℝ)/11) =
      8*Real.log 2 + Real.log (3143/2816) := by
    rw [he, cutoff_log_pow_two_mul 8 (3143/2816) (by norm_num)]
    norm_num
  have hi : (11:ℝ)/3143 = ((3143:ℝ)/11)⁻¹ := by norm_num
  rw [hi, Real.log_inv, hh]
  linarith only [cutoff_log_two_bounds.2,hc]

theorem cutoff_log_54789_upper :
    Real.log 54789 < (10911245:ℝ)/1000000 := by
  have hc : Real.log ((54789:ℝ)/32768) < (5140371:ℝ)/10000000 := by
    apply cutoff_log_upper_cert (22021/87557) (54789/32768)
      (5140371/10000000) 7 (by norm_num) (by norm_num) (by norm_num)
    norm_num [cutoffLogHi, cutoffSeries]
  have he : (54789:ℝ) = (2:ℝ)^15*(54789/32768) := by norm_num
  rw [he, cutoff_log_pow_two_mul 15 (54789/32768) (by norm_num)]
  linarith only [cutoff_log_two_bounds.2,hc]

theorem cutoff_log_60114_upper :
    Real.log 60114 < (11003999:ℝ)/1000000 := by
  have hc : Real.log ((60114:ℝ)/32768) < (6067905:ℝ)/10000000 := by
    apply cutoff_log_upper_cert (27346/92882) (60114/32768)
      (6067905/10000000) 7 (by norm_num) (by norm_num) (by norm_num)
    norm_num [cutoffLogHi, cutoffSeries]
  have he : (60114:ℝ) = (2:ℝ)^15*(60114/32768) := by norm_num
  rw [he, cutoff_log_pow_two_mul 15 (60114/32768) (by norm_num)]
  linarith only [cutoff_log_two_bounds.2,hc]

theorem cutoff_log2_pow_two (n : ℕ) :
    log2 ((2:ℝ)^n) = (n:ℝ) := by
  unfold log2
  rw [Real.log_pow]
  field_simp [cutoff_log_two_pos.ne']

theorem cutoff_left_pow_eq_exp (n : ℕ) (r : ℝ) :
    cutoffLeft ((2:ℝ)^n) r =
      Real.exp (Real.log (11/3143)+(n:ℝ)*Real.log 2-kappa*r) := by
  have hpow : Real.exp ((n:ℝ)*Real.log 2) = (2:ℝ)^n := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
  unfold cutoffLeft
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_add,
    Real.exp_log (by norm_num : (0:ℝ)<11/3143), hpow]
  ring

theorem cutoff_log2_lt_thirteen {x : ℝ} (hx : 0 < x)
    (h : x < (2:ℝ)^13) : log2 x < 13 := by
  have hh := Real.log_lt_log hx h
  rw [Real.log_pow] at hh
  unfold log2
  apply (div_lt_iff₀ cutoff_log_two_pos).2
  simpa only [Nat.cast_ofNat] using hh

-- Shared elementary consumer: n variable, no large-power normalization.
theorem cutoff_endpoint_of_logs (n : ℕ) (r A : ℝ)
    (hr : 0 < r) (hA : A = 101+75*(n:ℝ)+13)
    (hsmall : 35*r/695 < (2:ℝ)^13)
    (hlog : Real.log A <
      Real.log (11/3143)+(n:ℝ)*Real.log 2-kappa*r) :
    A < cutoffLeft ((2:ℝ)^n) r ∧ 0 < F ((2:ℝ)^n) r := by
  have hApos : 0 < A := by
    rw [hA]
    positivity
  have hleft : A < cutoffLeft ((2:ℝ)^n) r := by
    rw [cutoff_left_pow_eq_exp]
    exact (Real.log_lt_iff_lt_exp hApos).1 hlog
  have hlast : log2 (35*r/695) < 13 :=
    cutoff_log2_lt_thirteen (by positivity) hsmall
  refine ⟨hleft, ?_⟩
  unfold F
  rw [cutoff_log2_pow_two]
  linarith only [hleft,hA,hlast]

-- Independent 729 certificate; shares only elementary scalar lemmas.
theorem cutoff_729_pair :
    (54789:ℝ) < cutoffLeft ((2:ℝ)^729) 108748 ∧
    0 < F ((2:ℝ)^729) 108748 := by
  apply cutoff_endpoint_of_logs 729 108748 54789
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := cutoff_log_two_signed_lower
  have hk := cutoff_kappa_bounds.2
  have hc := cutoff_log_coeff_lower
  have hA := cutoff_log_54789_upper
  linarith only [h2,hk,hc,hA]

theorem cutoff_729_endpoint : 0 < F ((2:ℝ)^729) 108748 :=
  cutoff_729_pair.2

-- Independent 800 certificate; does not invoke the 729 certificate.
theorem cutoff_800_pair :
    (60114:ℝ) < cutoffLeft ((2:ℝ)^800) 119678 ∧
    0 < F ((2:ℝ)^800) 119678 := by
  apply cutoff_endpoint_of_logs 800 119678 60114
    (by norm_num) (by norm_num) (by norm_num)
  have h2 := cutoff_log_two_signed_lower
  have hk := cutoff_kappa_bounds.2
  have hc := cutoff_log_coeff_lower
  have hA := cutoff_log_60114_upper
  linarith only [h2,hk,hc,hA]

theorem cutoff_800_endpoint : 0 < F ((2:ℝ)^800) 119678 :=
  cutoff_800_pair.2

theorem cutoff_log_slope : (75:ℝ)/Real.log 2 < 110 := by
  apply (div_lt_iff₀ cutoff_log_two_pos).2
  linarith only [cutoff_log_two_signed_lower]

theorem cutoff_extend_p {p₀ p r : ℝ}
    (hp₀ : 0 < p₀) (hp : p₀ ≤ p)
    (hleft : 110 ≤ cutoffLeft p₀ r)
    (hF : 0 < F p₀ r) : 0 < F p r := by
  let t : ℝ := Real.log (p/p₀)
  have hpp : 0 < p := hp₀.trans_le hp
  have hratio : (1:ℝ) ≤ p/p₀ := by
    apply (le_div_iff₀ hp₀).2
    simpa only [one_mul] using hp
  have ht : 0 ≤ t := Real.log_nonneg hratio
  have hexp : Real.exp t = p/p₀ :=
    Real.exp_log (div_pos hpp hp₀)
  have hpeq : p = p₀*Real.exp t := by
    rw [hexp]
    field_simp [hp₀.ne'] <;> ring
  have hL : cutoffLeft p r = cutoffLeft p₀ r*Real.exp t := by
    unfold cutoffLeft
    rw [hpeq]
    ring
  have hlog : log2 p = log2 p₀ + t/Real.log 2 := by
    unfold log2
    calc
      Real.log p / Real.log 2 =
          Real.log (p₀*Real.exp t) / Real.log 2 := by rw [← hpeq]
      _ = _ := by
        rw [Real.log_mul hp₀.ne' (Real.exp_pos t).ne', Real.log_exp]
        ring
  have hlog75 : 75*log2 p = 75*log2 p₀ + (75/Real.log 2)*t := by
    rw [hlog]
    ring
  have hB : 0 ≤ cutoffLeft p₀ r := by linarith only [hleft]
  have hmul : cutoffLeft p₀ r*(t+1) ≤ cutoffLeft p r := by
    rw [hL]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) hB
  have hs : (75/Real.log 2)*t ≤ cutoffLeft p₀ r*t :=
    mul_le_mul_of_nonneg_right (cutoff_log_slope.le.trans hleft) ht
  have hdelta : cutoffLeft p₀ r + (75/Real.log 2)*t ≤ cutoffLeft p r := by
    calc
      _ ≤ cutoffLeft p₀ r + cutoffLeft p₀ r*t := add_le_add (le_refl (cutoffLeft p₀ r)) hs
      _ = cutoffLeft p₀ r*(t+1) := by ring
      _ ≤ _ := hmul
  unfold F at hF ⊢
  rw [hlog75]
  linarith only [hF,hdelta]

theorem cutoff_decrease_r {p r s : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hrs : r ≤ s) :
    F p s ≤ F p r := by
  have hk := cutoff_kappa_bounds.1
  have harg : -(kappa*s) ≤ -(kappa*r) :=
    neg_le_neg (mul_le_mul_of_nonneg_left hrs hk.le)
  have hl : cutoffLeft p s ≤ cutoffLeft p r := by
    unfold cutoffLeft
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) (by positivity)
  have hx : 0 < (35*r/695 : ℝ) := by positivity
  have hxy : (35*r/695 : ℝ) ≤ 35*s/695 := by linarith only [hrs]
  have hlog : log2 (35*r/695) ≤ log2 (35*s/695) := by
    unfold log2
    exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) cutoff_log_two_pos.le
  unfold F
  linarith only [hl,hlog]

-- Uniform scalar regions. These are not native-cycle statements.
theorem cutoff_729_region {p r : ℝ}
    (hp : (2:ℝ)^729 ≤ p) (hr : 0 < r) (hrcap : r ≤ 108748) :
    0 < F p r := by
  have hbase : (110:ℝ) ≤ cutoffLeft ((2:ℝ)^729) 108748 :=
    (show (110:ℝ) ≤ 54789 by norm_num).trans cutoff_729_pair.1.le
  have hcap : 0 < F p 108748 :=
    cutoff_extend_p (by positivity) hp hbase cutoff_729_endpoint
  exact hcap.trans_le
    (cutoff_decrease_r ((show (0:ℝ) < (2:ℝ)^729 by positivity).trans_le hp)
      hr hrcap)

theorem cutoff_800_region {p r : ℝ}
    (hp : (2:ℝ)^800 ≤ p) (hr : 0 < r) (hrcap : r ≤ 119678) :
    0 < F p r := by
  have hbase : (110:ℝ) ≤ cutoffLeft ((2:ℝ)^800) 119678 :=
    (show (110:ℝ) ≤ 60114 by norm_num).trans cutoff_800_pair.1.le
  have hcap : 0 < F p 119678 :=
    cutoff_extend_p (by positivity) hp hbase cutoff_800_endpoint
  exact hcap.trans_le
    (cutoff_decrease_r ((show (0:ℝ) < (2:ℝ)^800 by positivity).trans_le hp)
      hr hrcap)

end CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.cutoff_729_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.cutoff_729_endpoint

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.cutoff_800_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.cutoff_800_endpoint

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.cutoff_729_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.cutoff_729_region

/-- info: 'CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.cutoff_800_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CollatzR49PhaseOneCompilerProbeR2.FrozenGap.StrictRunCount.cutoff_800_region


