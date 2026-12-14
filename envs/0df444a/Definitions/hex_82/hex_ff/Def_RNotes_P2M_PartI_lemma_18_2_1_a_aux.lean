-- Prove2me | Definitions.hex_82.hex_ff.Def_RNotes_P2M_PartI_lemma_18_2_1_a_aux
-- name    : RNotes_P2M_PartI_lemma_18_2_1_a_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:30:12.835877+00:00
-- url     : https://prove2.me/theorems/82ff043c-5059-5edc-b048-56464a33e845
-- title:
--   Lost Notebook formalization support module P2M.PartI.lemma_18_2_1_a_aux
-- statement:
--   Support module `RNotes.P2M.PartI.lemma_18_2_1_a_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.lemma_18_2_1_a_aux of the rnote repository at d8d674d3.

import Mathlib
import Definitions.hex_d8.hex_36.Def_RNotes_PartI_Chapter05_ClassInvariantDefs
import Definitions.hex_b8.hex_48.Def_RamanujanLostNotebook_PartI_ch18_ch18EllipticZ

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! Auxiliary lemmas for `lemma_18_2_1_a`: the hypergeometric evaluation of the
complete elliptic integral, `K(√t) = π/2 · Z(t)`. -/

namespace RamanujanLostNotebook.PartI

/-- Ratio recurrence for the generalized binomial coefficient. -/
private lemma ring_choose_succ_ratio (r : ℝ) (n : ℕ) :
    Ring.choose r (n + 1) = Ring.choose r n * (r - n) / (n + 1) := by
  have h3 : (descPochhammer ℤ (n + 1)).smeval r
      = (descPochhammer ℤ n).smeval r * (r - n) := by
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
      Polynomial.smeval_X, Polynomial.smeval_natCast]
    simp only [pow_zero, smul_eq_mul, pow_one]
    ring
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r (n + 1)
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose r n
  rw [h3, h2] at h1
  simp only [nsmul_eq_mul] at h1
  have hfact : ((n + 1).factorial : ℝ) = (n.factorial : ℝ) * (n + 1) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfact] at h1
  have hnf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hcancel : Ring.choose r n * (r - n) = (n + 1) * Ring.choose r (n + 1) := by
    apply mul_left_cancel₀ hnf
    linear_combination h1
  rw [eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0)]
  linear_combination -hcancel

private lemma choose_ratio (n : ℕ) :
    (Nat.choose (2*(n+1)) (n+1) : ℝ) / 4^(n+1)
      = (Nat.choose (2*n) n : ℝ) / 4^n * ((2*(n:ℝ)+1) / (2*(n+1))) := by
  have hnat := Nat.succ_mul_centralBinom_succ n
  have hnat' : ((n : ℝ) + 1) * (Nat.choose (2*(n+1)) (n+1) : ℝ)
      = 2 * (2*(n:ℝ) + 1) * (Nat.choose (2*n) n : ℝ) := by
    exact_mod_cast hnat
  have h4 : (4:ℝ) ^ (n+1) = 4 ^ n * 4 := by ring
  rw [h4]
  rw [div_eq_iff (by positivity : (4:ℝ)^n * 4 ≠ 0)]
  field_simp
  nlinarith [hnat']

/-- `Ring.choose (n - 1/2) n = binom(2n,n) / 4^n`. -/
theorem ch18_choose_half (n : ℕ) :
    Ring.choose ((n : ℝ) - 1/2) n = (Nat.choose (2*n) n : ℝ) / 4^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpascal := Ring.choose_succ_succ ((n : ℝ) - 1/2) n
    have harg : (n : ℝ) - 1/2 + 1 = ((n + 1 : ℕ) : ℝ) - 1/2 := by push_cast; ring
    rw [harg] at hpascal
    have hratio : Ring.choose ((n : ℝ) - 1/2) (n + 1)
        = Ring.choose ((n : ℝ) - 1/2) n * (-(1/2)) / (n + 1) := by
      rw [ring_choose_succ_ratio]
      congr 2
      push_cast; ring
    rw [hpascal, hratio, ih]
    rw [choose_ratio]
    field_simp
    ring

/-- `∫_0^{π/2} sin^{2n} = (π/2) · binom(2n,n)/4^n`. -/
theorem ch18_integral_sin_even (n : ℕ) :
    ∫ θ in (0:ℝ)..(Real.pi/2), Real.sin θ ^ (2*n)
      = (Real.pi/2) * ((Nat.choose (2*n) n : ℝ) / 4^n) := by
  induction n with
  | zero =>
    simp [intervalIntegral.integral_const]
  | succ n ih =>
    have hrec := integral_sin_pow (a := (0:ℝ)) (b := Real.pi/2) (n := 2*n)
    simp only [Real.sin_zero, Real.cos_pi_div_two, zero_pow (by omega : 2*n+1 ≠ 0),
      zero_mul, one_mul, sub_zero, zero_div, zero_add] at hrec
    rw [choose_ratio]
    rw [show 2 * (n+1) = 2*n + 2 by ring]
    rw [hrec, ih]
    push_cast
    ring

noncomputable def ch18c (n : ℕ) : ℝ := (Nat.choose (2*n) n : ℝ) / 4^n

theorem ch18c_nonneg (n : ℕ) : 0 ≤ ch18c n := by
  unfold ch18c; positivity

theorem ch18c_le_one (n : ℕ) : ch18c n ≤ 1 := by
  unfold ch18c
  have hnat : Nat.choose (2 * n) n ≤ 4 ^ n := Nat.centralBinom_le_four_pow n
  have hreal : (Nat.choose (2 * n) n : ℝ) ≤ (4 : ℝ) ^ n := by exact_mod_cast hnat
  rw [div_le_one (by positivity)]
  exact hreal

/-- Pointwise binomial expansion `(1-y)^{-1/2} = ∑ binom(2n,n)/4^n · y^n`. -/
theorem ch18_binom_series (y : ℝ) (hy : |y| < 1) :
    HasSum (fun n : ℕ => ch18c n * y^n) (1 / (1-y)^((1:ℝ)/2)) := by
  have hps := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1/2)
  have hmem : y ∈ Metric.eball (0:ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, ENNReal.ofReal_lt_one]
    exact hy
  have h := hps.hasSum hmem
  simp only [zero_add] at h
  refine h.congr_fun ?_
  intro n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  have harg : (1/2 : ℝ) + n - 1 = (n:ℝ) - 1/2 := by push_cast; ring
  rw [harg, ch18_choose_half]
  rfl

noncomputable def ch18Term (t : ℝ) (n : ℕ) : C(ℝ, ℝ) :=
  ⟨fun θ => ch18c n * (t * Real.sin θ ^ 2) ^ n, by fun_prop⟩

/-- `K(√t) = π/2 · Z(t)` for `0 < t < 1`. -/
theorem ch18_K_series (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    RNotes.PartI.Chapter05.ClassInvariantDefs.completeEllipticK (Real.sqrt t)
      = Real.pi/2 * ch18EllipticZ t := by
  have hterm : ∀ θ : ℝ, HasSum (fun n : ℕ => ch18Term t n θ)
      (1 / Real.sqrt (1 - t * Real.sin θ ^ 2)) := by
    intro θ
    have hy : |t * Real.sin θ ^ 2| < 1 := by
      rw [abs_of_nonneg (mul_nonneg ht0.le (sq_nonneg _))]
      nlinarith [Real.sin_sq_le_one θ, ht0, ht1]
    have h := ch18_binom_series (t * Real.sin θ ^ 2) hy
    rw [Real.sqrt_eq_rpow]
    simpa only [ch18Term, ContinuousMap.coe_mk] using h
  let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc 0 (Real.pi/2), isCompact_uIcc⟩
  have hbound : ∀ n : ℕ, ‖(ch18Term t n).restrict K‖ ≤ ch18c n * t^n := by
    intro n
    apply (ContinuousMap.norm_le _ (mul_nonneg (ch18c_nonneg n) (pow_nonneg ht0.le n))).mpr
    intro θ
    change ‖ch18Term t n (θ:ℝ)‖ ≤ ch18c n * t^n
    simp only [ch18Term, ContinuousMap.coe_mk]
    have htsin : t * Real.sin θ ^ 2 ≤ t := by
      nlinarith [Real.sin_sq_le_one θ, ht0]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ch18c_nonneg n), norm_pow,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0.le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht0.le (sq_nonneg _)) htsin n)
      (ch18c_nonneg n)
  have hweights : Summable (fun n : ℕ => ch18c n * t^n) := by
    have hgeom : Summable (fun n : ℕ => (1:ℝ) * t^n) := by
      simpa using summable_geometric_of_lt_one ht0.le ht1
    exact hgeom.of_nonneg_of_le (fun n => mul_nonneg (ch18c_nonneg n) (pow_nonneg ht0.le n))
      (fun n => mul_le_mul_of_nonneg_right (ch18c_le_one n) (pow_nonneg ht0.le n))
  have hsumNorm : Summable (fun n : ℕ => ‖(ch18Term t n).restrict K‖) :=
    hweights.of_nonneg_of_le (fun n => norm_nonneg _) hbound
  have hintegral : ∀ n : ℕ, ∫ θ in (0:ℝ)..(Real.pi/2), ch18Term t n θ
      = Real.pi/2 * (ch18c n ^ 2 * t^n) := by
    intro n
    simp only [ch18Term, ContinuousMap.coe_mk]
    rw [intervalIntegral.integral_const_mul]
    have hpow : ∫ θ in (0:ℝ)..(Real.pi/2), (t * Real.sin θ ^ 2)^n
        = ∫ θ in (0:ℝ)..(Real.pi/2), t^n * Real.sin θ ^ (2*n) := by
      apply intervalIntegral.integral_congr
      intro θ _
      change (t * Real.sin θ ^ 2)^n = t^n * Real.sin θ ^ (2*n)
      rw [mul_pow]
      congr 1
      rw [← pow_mul]
    rw [hpow, intervalIntegral.integral_const_mul, ch18_integral_sin_even]
    simp only [ch18c]
    ring
  have hK : RNotes.PartI.Chapter05.ClassInvariantDefs.completeEllipticK (Real.sqrt t)
      = ∫ θ in (0:ℝ)..(Real.pi/2), 1 / Real.sqrt (1 - t * Real.sin θ ^ 2) := by
    unfold RNotes.PartI.Chapter05.ClassInvariantDefs.completeEllipticK
    rw [Real.sq_sqrt ht0.le]
  rw [hK]
  calc
    ∫ θ in (0:ℝ)..(Real.pi/2), 1 / Real.sqrt (1 - t * Real.sin θ ^ 2)
        = ∫ θ in (0:ℝ)..(Real.pi/2), ∑' n : ℕ, ch18Term t n θ := by
          apply intervalIntegral.integral_congr
          intro θ _
          exact (hterm θ).tsum_eq.symm
    _ = ∑' n : ℕ, ∫ θ in (0:ℝ)..(Real.pi/2), ch18Term t n θ :=
          (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsumNorm).symm
    _ = ∑' n : ℕ, Real.pi/2 * (ch18c n ^ 2 * t^n) :=
          tsum_congr hintegral
    _ = Real.pi/2 * ∑' n : ℕ, ch18c n ^ 2 * t^n := by
          rw [tsum_mul_left]
    _ = Real.pi/2 * ch18EllipticZ t := by
          congr 1
          rw [show ch18EllipticZ t
              = ∑' n : ℕ, ((Nat.choose (2*n) n : ℝ)^2 / (16:ℝ)^n) * t^n from rfl]
          apply tsum_congr
          intro n
          have hcsq : ch18c n ^ 2 = (Nat.choose (2*n) n : ℝ)^2 / (16:ℝ)^n := by
            unfold ch18c
            rw [div_pow]
            have h16 : ((4:ℝ)^n)^2 = (16:ℝ)^n := by
              rw [← pow_mul, mul_comm, pow_mul]
              norm_num
            rw [h16]
          rw [hcsq]

end RamanujanLostNotebook.PartI


