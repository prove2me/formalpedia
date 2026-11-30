-- Prove2me | solution 2 for NCGchk.graviton_pair_uv_log_divergence
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T03:44:41.653624+00:00
-- url     : https://prove2.me/submissions/4ccceca8-b3d0-4682-946f-4dd9f9261f64

import Theorems.hex_93.hex_76.Thm_NullConeGravity_graviton_pair_weak_coupling_log
import Theorems.hex_33.hex_06.Thm_NullConeGravity_graviton_pair_cutoff_error
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds

open NullConeGravity Filter
open scoped Topology

/-- The scaled imaginary part of a retained mode differs from its linear sine term by at most 1/s. -/
private lemma mode_error (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : (k : ℝ) + 1 ≤ s) :
    |s ^ 3 * (pairTerm s k).im + 1 / (k + 1 : ℝ)| ≤ 1 / s := by
  let n : ℝ := k + 1
  have hn : 0 < n := by dsimp [n]; positivity
  have hphase : (Complex.exp (-2 * Complex.I * (k + 1 : ℂ) / (s : ℂ))).im =
      -Real.sin (2 * n / s) := by
    rw [Complex.exp_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
    dsimp [n]
    norm_num [Complex.mul_re, Complex.mul_im, neg_mul, neg_div]
  have hreal : 2 * (radialVar s k : ℂ) ^ 2 = ((2 * (radialVar s k) ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  have hterm : s ^ 3 * (pairTerm s k).im + 1 / n =
      (s / (2 * n ^ 2)) * (2 * n / s - Real.sin (2 * n / s)) := by
    rw [pairTerm, hreal, Complex.im_ofReal_mul, hphase]
    change s ^ 3 * (2 * (1 / (2 * s * n)) ^ 2 * _) + 1 / n = _
    field_simp
    ring
  change |s ^ 3 * (pairTerm s k).im + 1 / n| ≤ 1 / s
  rw [hterm, abs_mul, abs_of_pos (by positivity : 0 < s / (2 * n ^ 2))]
  calc
    _ ≤ (s / (2 * n ^ 2)) * (|2 * n / s| ^ 3 / 6) :=
      mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le _) (by positivity)
    _ = 2 * n / (3 * s ^ 2) := by
      rw [abs_of_pos (by positivity)]
      field_simp
      ring
    _ ≤ 1 / s := by
      apply (div_le_div_iff₀ (by positivity) hs).mpr
      have hns : n * s ≤ s * s := mul_le_mul_of_nonneg_right hk hs.le
      nlinarith

private lemma finite_error (s : ℝ) (hs : 0 < s) (N : ℕ) (hN : (N : ℝ) ≤ s) :
    |s ^ 3 * (∑ k ∈ Finset.range N, pairTerm s k).im + (harmonic N : ℝ)| ≤ 1 := by
  have hsum : (∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1)) = (harmonic N : ℝ) := by
    simp [harmonic, Rat.cast_sum, one_div]
  rw [← hsum, Complex.im_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) / s := by
      apply Finset.sum_le_sum
      intro k hk
      have hsucc : k + 1 ≤ N := Finset.mem_range.mp hk
      exact mode_error s hs k ((by exact_mod_cast hsucc : (k : ℝ) + 1 ≤ (N : ℝ)).trans hN)
    _ = (N : ℝ) / s := by simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hs).mpr hN

private noncomputable def cutoffSum (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (1 : ℝ) / (k + 1)

private theorem uniform_difference (N : ℕ) (hN : 2 ≤ N) :
    |(N : ℝ) ^ 3 * (pairAmplitude N).im + cutoffSum N| ≤ 2 := by
  have hN0 : 0 < N := by omega
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN0
  have hN1 : 1 ≤ N := by omega
  let finite := ∑ k ∈ Finset.range N, pairTerm N k
  have hcutoff : cutoffSum N = (harmonic N : ℝ) := by
    simp [cutoffSum, harmonic, Rat.cast_sum, one_div]
  have hfinite : |(N : ℝ) ^ 3 * finite.im + cutoffSum N| ≤ 1 := by
    rw [hcutoff]
    exact finite_error N hNpos N le_rfl
  have htail : |(N : ℝ) ^ 3 * ((pairAmplitude N).im - finite.im)| ≤ 1 := by
    have him : |(pairAmplitude N).im - finite.im| ≤ ‖pairAmplitude N - finite‖ := by
      simpa only [Complex.sub_im] using Complex.abs_im_le_norm (pairAmplitude N - finite)
    rw [abs_mul, abs_of_pos (pow_pos hNpos 3)]
    calc
      _ ≤ (N : ℝ) ^ 3 * (1 / (2 * (N : ℝ) ^ 2 * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (him.trans (graviton_pair_cutoff_error N hNpos N hN1)) (by positivity)
      _ = (1 : ℝ) / 2 := by field_simp <;> ring
      _ ≤ 1 := by norm_num
  calc
    _ = |(N : ℝ) ^ 3 * ((pairAmplitude N).im - finite.im) +
        ((N : ℝ) ^ 3 * finite.im + cutoffSum N)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 2 := by linarith

theorem solution :
    Tendsto (fun N : ℕ => cutoffSum N / Real.log N) atTop (𝓝 (1 : ℝ)) := by
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have herror : Tendsto
      (fun N : ℕ => ((N : ℝ) ^ 3 * (pairAmplitude N).im + cutoffSum N) / Real.log N)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hlog)
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have hNat : 1 < N := by omega
    have hN' : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hNat
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.log_pos hN')]
    exact div_le_div_of_nonneg_right (uniform_difference N hN) (Real.log_pos hN').le
  have hweak := (graviton_pair_weak_coupling_log.comp tendsto_natCast_atTop_atTop).neg
  have hlimit := hweak.add herror
  rw [show -(-1 : ℝ) + 0 = 1 by norm_num] at hlimit
  apply hlimit.congr
  intro N
  dsimp only [Function.comp_def]
  ring
