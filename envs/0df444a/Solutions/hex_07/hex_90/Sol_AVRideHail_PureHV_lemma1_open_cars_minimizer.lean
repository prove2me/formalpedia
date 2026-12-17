-- Prove2me | solution 1 for AVRideHail.PureHV.lemma1_open_cars_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:44:10.841483+00:00
-- url     : https://prove2.me/submissions/65a83844-08c2-41c1-b2f8-d7f7462ce016

import Definitions.hex_b1.hex_f7.Def_AVRideHail_PureHV_Model
import Mathlib

open AVRideHail.PureHV Real

theorem solution (P : MarketParams) (ha : 0 < P.a) (hr0 : 0 < P.r)
    (hr1 : P.r < 1) (ht2 : 0 < P.t2) (d : ℝ) (hd : 0 < d) (s0 : ℝ)
    (hs0 : s0 = (P.r * P.a) ^ (1 / (P.r + 1)) * d ^ (1 / (P.r + 1))) :
    0 < s0 ∧ s0 + d * (P.a * s0 ^ (-P.r) + P.t2) = nMin P d ∧
      ∀ s : ℝ, 0 < s → s ≠ s0 → nMin P d < s + d * (P.a * s ^ (-P.r) + P.t2) := by
  set r := P.r with hrdef
  set a := P.a with hadef
  have hq : 0 < r + 1 := by linarith
  have hqne : r + 1 ≠ 0 := hq.ne'
  set R := Real.log r
  set A := Real.log a
  set D := Real.log d
  set E := Real.exp ((A + D - r * R) / (r + 1)) with hE
  have hs0' : s0 = Real.exp ((R + A + D) / (r + 1)) := by
    rw [hs0, Real.rpow_def_of_pos (mul_pos hr0 ha), Real.rpow_def_of_pos hd, ← Real.exp_add,
      Real.log_mul hr0.ne' ha.ne']
    congr 1; field_simp; ring
  have hs0pos : 0 < s0 := by rw [hs0']; exact Real.exp_pos _
  have hexp_r : ∀ X : ℝ, r * Real.exp X = Real.exp (R + X) := fun X => by
    rw [Real.exp_add, Real.exp_log hr0]
  have hda : ∀ X : ℝ, d * (a * Real.exp X) = Real.exp (D + A + X) := fun X => by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hd, Real.exp_log ha]; ring
  -- value at s0
  have hf0 : s0 + d * (a * s0 ^ (-r)) = (r + 1) * E := by
    rw [Real.rpow_def_of_pos hs0pos, hda, hs0', Real.log_exp]
    have e1 : Real.exp ((R + A + D) / (r + 1)) = r * E := by
      rw [hexp_r]; congr 1; field_simp; ring
    have e2 : Real.exp (D + A + (R + A + D) / (r + 1) * -r) = E := by
      rw [hE]; congr 1; field_simp; ring
    rw [e1, e2]; ring
  -- nMin
  have hn : nMin P d = (r + 1) * E + P.t2 * d := by
    unfold nMin aTilde
    rw [← hrdef, ← hadef]
    rw [Real.rpow_def_of_pos hr0, Real.rpow_def_of_pos ha, Real.rpow_def_of_pos hr0,
      Real.rpow_def_of_pos hd]
    have e1 : (Real.exp (R * (1 / (r + 1))) * Real.exp (A * (1 / (r + 1))) +
        Real.exp (R * (-r / (r + 1))) * Real.exp (A * (1 / (r + 1)))) *
        Real.exp (D * (1 / (r + 1))) = (r + 1) * E := by
      rw [add_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, add_mul,
        one_mul, hexp_r]
      rw [hE]; congr 1
      · congr 1; field_simp; ring
      · congr 1; field_simp; ring
    rw [e1]
  refine ⟨hs0pos, ?_, ?_⟩
  · rw [hn, ← hf0]; ring
  · intro s hs hne
    rw [hn]
    suffices h : (r + 1) * E < s + d * (a * s ^ (-r)) by linarith
    set w1 := r / (r + 1)
    set w2 := 1 / (r + 1)
    have hw1 : 0 < w1 := div_pos hr0 hq
    have hw2 : 0 < w2 := div_pos one_pos hq
    have hw : w1 + w2 = 1 := by simp only [w1, w2]; field_simp
    set p1 := (r + 1) * s / r
    set p2 := (r + 1) * (d * (a * s ^ (-r)))
    have hsp : 0 < s ^ (-r) := Real.rpow_pos_of_pos hs _
    have hp1 : 0 < p1 := div_pos (mul_pos hq hs) hr0
    have hp2 : 0 < p2 := mul_pos hq (mul_pos hd (mul_pos ha hsp))
    have hne' : p1 ≠ p2 := by
      intro heq
      apply hne
      have hl := congrArg Real.log heq
      simp only [p1, p2] at hl
      rw [Real.log_div (mul_pos hq hs).ne' hr0.ne', Real.log_mul hqne hs.ne',
        Real.log_mul hqne (mul_pos hd (mul_pos ha hsp)).ne',
        Real.log_mul hd.ne' (mul_pos ha hsp).ne', Real.log_mul ha.ne' hsp.ne',
        Real.log_rpow hs] at hl
      have hls : Real.log s = (R + A + D) / (r + 1) := by
        field_simp; linarith
      rw [hs0', ← hls, Real.exp_log hs]
    have amgm := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos hw1 hw2 hp1.le hp2.le hw).2 hne'
    have hlhs : p1 ^ w1 * p2 ^ w2 = (r + 1) * E := by
      rw [Real.rpow_def_of_pos hp1, Real.rpow_def_of_pos hp2, ← Real.exp_add]
      simp only [p1, p2]
      rw [Real.log_div (mul_pos hq hs).ne' hr0.ne', Real.log_mul hqne hs.ne',
        Real.log_mul hqne (mul_pos hd (mul_pos ha hsp)).ne',
        Real.log_mul hd.ne' (mul_pos ha hsp).ne', Real.log_mul ha.ne' hsp.ne',
        Real.log_rpow hs]
      have hq' : ∀ X : ℝ, (r + 1) * Real.exp X = Real.exp (Real.log (r + 1) + X) := fun X => by
        rw [Real.exp_add, Real.exp_log hq]
      rw [hE, hq']
      congr 1; simp only [w1, w2]; field_simp; ring
    have hrhs : w1 * p1 + w2 * p2 = s + d * (a * s ^ (-r)) := by
      simp only [w1, w2, p1, p2]; field_simp
    rw [hlhs, hrhs] at amgm
    exact amgm
