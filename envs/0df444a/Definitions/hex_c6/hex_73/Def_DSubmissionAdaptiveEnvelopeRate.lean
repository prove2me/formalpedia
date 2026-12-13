-- Prove2me | Definitions.hex_c6.hex_73.Def_DSubmissionAdaptiveEnvelopeRate
-- name    : DSubmissionAdaptiveEnvelopeRate
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T16:44:21.314827+00:00
-- url     : https://prove2.me/theorems/c6738e3a-3097-5ccc-9c6b-2406d86a82fb
-- title:
--   D module Submission.AdaptiveEnvelopeRate
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A positive, monotone natural work allowance with polynomially bounded words.
The real rate includes both the square root normalization and the subpower loss. -/
namespace OAI.PowerSaving

structure WidthRate where
  cost : ℕ → ℕ
  positive : ∀ k, 1 ≤ cost k
  mono : Monotone cost
  poly : ∃ d : ℕ, ∀ k, cost k ≤ (k+2)^d

namespace AdaptiveEnvelope
open Real
noncomputable section

def slack (t : ℝ) := sqrt (t * log (1+t))
def realRate (C y : ℝ) := sqrt y * exp (C * slack (log y))
def cost (C : ℝ) (k : ℕ) := ⌈realRate C (k+1)⌉₊

lemma slack_mono {s t : ℝ} (hs : 0 ≤ s) (h : s ≤ t) : slack s ≤ slack t := by
  apply sqrt_le_sqrt
  exact mul_le_mul h (log_le_log (by linarith) (by linarith))
    (log_nonneg (by linarith)) (hs.trans h)

lemma rate_mono {C x y : ℝ} (hc : 0 ≤ C) (hx : 1 ≤ x) (h : x ≤ y) :
    realRate C x ≤ realRate C y := by
  apply mul_le_mul (sqrt_le_sqrt h) _ (exp_pos _).le (sqrt_nonneg _)
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (slack_mono (log_nonneg hx)
    (log_le_log (by linarith) h)) hc)

lemma slack_le {t : ℝ} (ht : 0 ≤ t) : slack t ≤ t := by
  apply (sqrt_le_iff).2 ⟨ht, ?_⟩
  have hh := log_le_sub_one_of_pos (show 0 < 1+t by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hh ht]

def rate (C : ℝ) (hc : 0 ≤ C) : WidthRate where
  cost := cost C
  positive k := Nat.one_le_ceil_iff.mpr (mul_pos (sqrt_pos_of_pos (by positivity)) (exp_pos _))
  mono := by
    intro j k h
    apply Nat.ceil_mono
    apply rate_mono hc
    · linarith [(Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
    · exact_mod_cast Nat.add_le_add_right h 1
  poly := by
    refine ⟨⌈C⌉₊ + 1, fun k => Nat.ceil_le.mpr ?_⟩
    let y : ℝ := k+1
    have hy : 1 ≤ y := by dsimp [y]; linarith [(Nat.cast_nonneg k : 0 ≤ (k:ℝ))]
    have hyp : 0 < y := by linarith
    have ht := log_nonneg hy
    have hh : sqrt y ≤ y := (sqrt_le_iff).2 ⟨hyp.le, by nlinarith⟩
    have he : C * slack (log y) ≤ (⌈C⌉₊ : ℝ) * log y :=
      (mul_le_mul_of_nonneg_left (slack_le ht) hc).trans
        (mul_le_mul_of_nonneg_right (Nat.le_ceil C) ht)
    have hpow : exp ((⌈C⌉₊ : ℝ) * log y) = y ^ ⌈C⌉₊ := by
      rw [Real.exp_nat_mul, Real.exp_log hyp]
    change sqrt y * exp (C * slack (log y)) ≤ _
    calc
      _ ≤ y * exp ((⌈C⌉₊ : ℝ) * log y) :=
        mul_le_mul hh (exp_le_exp.mpr he) (exp_pos _).le hyp.le
      _ = y ^ (⌈C⌉₊ + 1) := by rw [hpow, pow_succ'];
      _ ≤ _ := by push_cast; gcongr; dsimp [y]; linarith

/-- Work per Walsh cell supplied by the weighted orthogonal cover at width k. -/
def coverRate (C : ℝ) (hc : 0 ≤ C) : WidthRate where
  cost k := ⌈sqrt ((k:ℝ)+1) * exp (C * sqrt (log ((k:ℝ)+1)))⌉₊
  positive k := Nat.one_le_ceil_iff.mpr (mul_pos (sqrt_pos_of_pos (by positivity)) (exp_pos _))
  mono := by
    intro j k hjk
    have h : (j:ℝ)+1 ≤ (k:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hjk 1
    exact Nat.ceil_mono (mul_le_mul (sqrt_le_sqrt h)
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (log_le_log (by positivity) h)) hc))
      (exp_pos _).le (sqrt_nonneg _))
  poly := by
    refine ⟨⌈2*C⌉₊ + 1, fun k => Nat.ceil_le.mpr ?_⟩
    let y : ℝ := k+2
    have hk : (0:ℝ) ≤ k := Nat.cast_nonneg _
    have hy : 2 ≤ y := by dsimp [y]; linarith
    have ht : 1/2 ≤ log y := by
      have := log_le_log (by norm_num : (0:ℝ)<2) hy
      have htwo := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)
      norm_num at htwo
      linarith
    have hroot : sqrt (log ((k:ℝ)+1)) ≤ 2 * log y := by
      apply (sqrt_le_iff).2 ⟨by linarith, ?_⟩
      have hl : log ((k:ℝ)+1) ≤ log y := log_le_log (by positivity) (by dsimp [y]; linarith)
      nlinarith [mul_nonneg (show 0 ≤ log y by linarith) (show 0 ≤ 4 * log y - 1 by linarith)]
    have hscalar : sqrt ((k:ℝ)+1) ≤ y := by
      apply (sqrt_le_iff).2 ⟨by linarith, ?_⟩
      dsimp [y]; nlinarith
    have he : C * sqrt (log ((k:ℝ)+1)) ≤ (⌈2*C⌉₊:ℝ) * log y := by
      calc _ ≤ C*(2*log y) := mul_le_mul_of_nonneg_left hroot hc
           _ = (2*C)*log y := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by linarith)
    calc
      _ ≤ y * exp ((⌈2*C⌉₊:ℝ) * log y) :=
        mul_le_mul hscalar (exp_le_exp.mpr he) (exp_pos _).le (by linarith)
      _ = y ^ (⌈2*C⌉₊+1) := by rw [exp_nat_mul, exp_log (by linarith), pow_succ']
      _ = _ := by simp [y]

end
end AdaptiveEnvelope
end OAI.PowerSaving


