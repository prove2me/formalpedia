-- Prove2me | solution 1 for BoundedPrimeGap.mellin_zhKernel
-- status  : ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-16T10:31:19.430871+00:00
-- url     : https://prove2.me/submissions/1d739d2e-bfa3-41c5-9490-3e9d33627db4

import Mathlib
import Definitions.hex_71.hex_6d.Def_ZhangMellinKernel_v1

open Filter Topology Set MeasureTheory Complex Real Asymptotics
open scoped Interval BigOperators
set_option autoImplicit false
set_option maxRecDepth 10000
open BoundedPrimeGap

lemma zhKernel_zero_eq :
    zhKernel 0 = (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) := by
  funext t
  simp [zhKernel]

/-- Local integrability on (0,∞). -/
lemma zhKernel_locallyIntegrable (m : ℕ) : LocallyIntegrableOn (zhKernel m) (Ioi 0) := by
  rw [locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed]
  intro K hK hKcompact
  have hcont : ContinuousOn (fun t : ℝ => ((-Real.log t) ^ m / (Nat.factorial m : ℝ) : ℂ)) K := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt (hK ht)
    fun_prop (disch := aesop)
  rw [show zhKernel m = (Set.Ioc (0 : ℝ) 1).indicator
        (fun t => ((-Real.log t) ^ m / (Nat.factorial m : ℝ) : ℂ)) by rfl]
  rw [integrableOn_indicator_iff measurableSet_Ioc]
  have hEq : Ioc (0 : ℝ) 1 ∩ K = Icc (0 : ℝ) 1 ∩ K := by
    ext x
    constructor
    · intro hx
      exact ⟨⟨hx.1.1.le, hx.1.2⟩, hx.2⟩
    · intro hx
      exact ⟨⟨lt_of_le_of_ne' hx.1.1 (ne_of_gt (hK hx.2)), hx.1.2⟩, hx.2⟩
  rw [hEq]
  exact (hcont.mono (inter_subset_right)).integrableOn_compact
    (hKcompact.inter_left isClosed_Icc)

/-- At infinity the kernel is eventually zero (supported in (0,1]). -/
lemma zhKernel_isBigO_top (m : ℕ) {a : ℝ} :
    zhKernel m =O[atTop] (fun t : ℝ => t ^ (-a)) := by
  refine (isBigO_zero (fun t : ℝ => t ^ (-a)) atTop).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  simp [zhKernel, show ¬ t ∈ Ioc (0 : ℝ) 1 from by intro h; exact (not_le_of_gt ht) h.2]

/-- At 0+ the kernel is O(t^{-b}) for b>0, from |log t|^m = o(t^{-b}). -/
lemma zhKernel_isBigO_zero (m : ℕ) {b : ℝ} (hb : 0 < b) :
    zhKernel m =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
  have hlittle : (fun t : ℝ => |Real.log t| ^ m) =o[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
    simpa only [Real.rpow_natCast] using
      (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (s := -b) (m : ℝ) (by linarith))
  have hbig : (fun t : ℝ => (Nat.factorial m : ℝ)⁻¹ * |Real.log t| ^ m) =O[𝓝[>] 0]
      (fun t : ℝ => t ^ (-b)) := (hlittle.const_mul_left _).isBigO
  have hnorm : (fun t : ℝ => ‖zhKernel m t‖) =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
    refine hbig.congr' ?_ EventuallyEq.rfl
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have htlog : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2
    simp [zhKernel, ht, abs_of_nonpos htlog, inv_mul_eq_div]
  exact isBigO_norm_left.mp hnorm

/-- Base case: m=0 Mellin transform is 1/s. -/
lemma mellin_zhKernel_zero (s : ℂ) (hs : 0 < s.re) : mellin (zhKernel 0) s = 1 / s := by
  rw [zhKernel_zero_eq]
  exact (hasMellin_one_Ioc hs).2

/-- Main: Mellin transform of the log-power kernel is 1/s^(m+1). -/

theorem solution (m : ℕ) (s : ℂ) (hs : 0 < s.re) :
    mellin (zhKernel m) s = 1 / s ^ (m + 1) := by
  induction m generalizing s with
  | zero => simpa using mellin_zhKernel_zero s hs
  | succ m ih =>
      let a : ℝ := s.re + 1
      let b : ℝ := s.re / 2
      have hb : b < s.re := by dsimp [b]; linarith
      have hbpos : 0 < b := by dsimp [b]; linarith
      have ha : s.re < a := by dsimp [a]; linarith
      have hderiv := mellin_hasDerivAt_of_isBigO_rpow
        (f := zhKernel m) (s := s) (a := a) (b := b)
        (zhKernel_locallyIntegrable m) (zhKernel_isBigO_top m) ha
        (zhKernel_isBigO_zero m hbpos) hb
      have hs0 : s ≠ 0 := by intro h; subst s; simp at hs
      have hderivH : HasDerivAt (fun z : ℂ => 1 / z ^ (m + 1))
          (-(m + 1 : ℂ) / s ^ (m + 2)) s := by
        have hp := (hasDerivAt_const (x := s) (c := (1 : ℂ))).div
          ((hasDerivAt_id s).pow (m + 1)) (pow_ne_zero (m + 1) hs0)
        simp only [Pi.pow_apply, id_eq, Nat.cast_add, Nat.cast_one,
          show m + 1 - 1 = m by omega] at hp
        have hval : (0 * s ^ (m + 1) - 1 * ((m + 1 : ℂ) * s ^ m * 1)) /
              (s ^ (m + 1)) ^ 2 = -(m + 1 : ℂ) / s ^ (m + 2) := by
          field_simp [hs0]
          ring
        rw [hval] at hp
        rw [show (fun z : ℂ => 1 / z ^ (m + 1)) = ((fun _ : ℂ => 1) / id ^ (m + 1)) by
          funext z
          rfl]
        exact hp
      have hrad : 0 < min b (a - s.re) := by apply lt_min <;> dsimp [b, a] <;> linarith
      have hev : (fun z : ℂ => mellin (zhKernel m) z) =ᶠ[𝓝 s]
          (fun z : ℂ => 1 / z ^ (m + 1)) := by
        filter_upwards [Metric.ball_mem_nhds s hrad] with z hz
        apply ih
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have hre : |z.re - s.re| ≤ ‖z - s‖ := by
          simpa only [sub_re] using Complex.abs_re_le_norm (z - s)
        have hzlt : |z.re - s.re| < min b (a - s.re) := lt_of_le_of_lt hre hz
        have hzlow : -b < z.re - s.re :=
          lt_of_le_of_lt (neg_le_neg (min_le_left b (a - s.re))) (neg_lt_of_abs_lt hzlt)
        linarith
      have hderivF : HasDerivAt (mellin (zhKernel m))
          (mellin (fun t : ℝ => Real.log t • zhKernel m t) s) s := hderiv.2
      have hDFeq : mellin (fun t : ℝ => Real.log t • zhKernel m t) s =
          -(m + 1 : ℂ) / s ^ (m + 2) := by
        have hc : HasDerivAt (fun z : ℂ => 1 / z ^ (m + 1))
            (mellin (fun t : ℝ => Real.log t • zhKernel m t) s) s :=
          hderivF.congr_of_eventuallyEq hev.symm
        exact hc.unique hderivH
      have hlogfun : (fun t : ℝ => Real.log t • zhKernel m t) =
          (fun t : ℝ => (-(m + 1 : ℂ)) • zhKernel (m + 1) t) := by
        funext t
        by_cases ht : t ∈ Ioc (0 : ℝ) 1
        · simp [zhKernel, ht, Algebra.smul_def]
          rw [Nat.factorial_succ, pow_succ]
          push_cast
          have hf : (Nat.factorial m : ℂ) ≠ 0 := by
            exact_mod_cast Nat.factorial_ne_zero m
          have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          field_simp [hf, hm1]
          ring
        · simp [zhKernel, ht]
      have hlogMellin : mellin (fun t : ℝ => Real.log t • zhKernel m t) s =
          -(m + 1 : ℂ) * mellin (zhKernel (m + 1)) s := by
        rw [hlogfun]
        simpa [smul_eq_mul] using mellin_const_smul (zhKernel (m + 1)) s (-(m + 1 : ℂ))
      have hcancel : (-(m + 1 : ℂ)) ≠ 0 := by
        apply neg_ne_zero.mpr
        exact_mod_cast Nat.succ_ne_zero m
      have heq : -(m + 1 : ℂ) * mellin (zhKernel (m + 1)) s =
          -(m + 1 : ℂ) * (1 / s ^ (m + 2)) := by
        rw [← hlogMellin, hDFeq]
        ring
      exact mul_left_cancel₀ hcancel heq
