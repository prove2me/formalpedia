-- Prove2me | Definitions.hex_18.hex_b7.Def_WSubmissionThreeSumLightLocalCoverMagnitude
-- name    : WSubmissionThreeSumLightLocalCoverMagnitude
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T19:09:17.946377+00:00
-- url     : https://prove2.me/theorems/18b70f0b-ea75-5055-b781-c9ade9209847
-- title:
--   W module Submission.ThreeSum.LightLocalCoverMagnitude
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_83.hex_61.Def_WSubmissionThreeSumLightLocalCoverLayout
import Definitions.hex_2e.hex_c9.Def_WSubmissionThreeSumLocalParameterBounds
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # One uniform exponential bound for all finite local-cover dimensions -/

namespace ThreeSum.LightLocalCoverMagnitude

open LocalCoverBounds GlobalEncoding LightLocalCoverSchedule LightLocalCoverLayout

def magnitude (h : ℕ) : ℕ := 2^(600000*(h+1)^2)

structure Bounds (h B : ℕ) : Prop where
  positive : 1 ≤ B
  width : 512*h+1 ≤ B
  vertices : LightLocalCoverLayout.vertices h+1 ≤ B
  prime : localPrime h+1 ≤ B
  cap : localBucketCap h+1 ≤ B
  candidates : rows h+1 ≤ B
  rounds : scheduleSize h+1 ≤ B
  decodePower : (localPrime h)^(2*(512*h)+1)+1 ≤ B
  maskPower : 2^(512*h+1)+1 ≤ B

theorem succ_pow_bound {x e : ℕ} (hx : x ≤ 2^e) : x+1 ≤ 2^(e+1) := by
  have hp := Nat.two_pow_pos e
  rw [pow_succ]
  omega

theorem cap_bound (h : ℕ) : localBucketCap h ≤ 2^(514*h+6) := by
  have hp := LocalParameterBounds.prime_bound h
  have hv : LightLocalCoverLayout.vertices h ≤ 2^(514*h+2) :=
    (LocalParameterBounds.vertex_bound h).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hc : localBucketCap h ≤ 5*localPrime h+4*LightLocalCoverLayout.vertices h := by
    unfold localBucketCap bucketCap
    exact (Nat.div_le_self _ _).trans (by
      change 4*(localPrime h+LightLocalCoverLayout.vertices h)+localPrime h-1 ≤ _
      omega)
  calc
    localBucketCap h ≤ 16*2^(514*h+2) := by omega
    _ = 2^(514*h+6) := by
      simp only [pow_add]
      norm_num <;> ring

theorem rounds_bound (h : ℕ) : scheduleSize h ≤ 2^(1029*h+16) := by
  have hp := LocalParameterBounds.prime_bound h
  have hp2 : localPrime h^2 ≤ 2^(2*(514*h+2)) := by
    calc
      _ ≤ (2^(514*h+2))^2 := Nat.pow_le_pow_left hp 2
      _ = _ := by rw [← pow_mul]; congr 1 <;> omega
  have hl : Nat.log2 (localPrime h^2) ≤ localPrime h^2 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.log_le_self 2 _
  have hlog : Nat.log2 (localPrime h^2)+1 ≤ 2^(2*(514*h+2)+1) :=
    (Nat.add_le_add_right hl 1).trans (succ_pow_bound hp2)
  have hlin : 2*h+1 ≤ 2^(h+2) := by
    have hh := Nat.lt_two_pow_self (n := h)
    have hpow := Nat.two_pow_pos h
    rw [pow_add]
    norm_num
    omega
  calc
    scheduleSize h = 320*(2*h+1)*(Nat.log2 (localPrime h^2)+1) := rfl
    _ ≤ (2^9)*(2^(h+2))*(2^(2*(514*h+2)+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by decide) hlin) hlog
    _ = 2^(1029*h+16) := by
      rw [← pow_add,← pow_add]
      congr 1
      omega

theorem bounds (h : ℕ) : Bounds h (magnitude h) := by
  have hs : 0 ≤ h*h := Nat.zero_le _
  have raise (e : ℕ) (he : e ≤ 600000*(h+1)^2) : 2^e ≤ magnitude h :=
    Nat.pow_le_pow_right (by decide) he
  have hp := LocalParameterBounds.prime_bound h
  have hN : rows h ≤ 2^((514*h+2)*(2*(512*h))) := by
    unfold rows
    calc
      _ ≤ (2^(514*h+2))^(2*(512*h)) := Nat.pow_le_pow_left hp _
      _ = _ := by rw [← pow_mul]
  have hP : (localPrime h)^(2*(512*h)+1) ≤ 2^((514*h+2)*(2*(512*h)+1)) := by
    calc
      _ ≤ (2^(514*h+2))^(2*(512*h)+1) := Nat.pow_le_pow_left hp _
      _ = _ := by rw [← pow_mul]
  refine ⟨by exact Nat.two_pow_pos _,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (LocalParameterBounds.width_bound h).trans (raise _ (by nlinarith only [hs]))
  · have hv : LightLocalCoverLayout.vertices h ≤ 2^(512*h) := Nat.choose_le_two_pow _ _
    exact (succ_pow_bound hv).trans (raise _ (by nlinarith only [hs]))
  · exact (succ_pow_bound hp).trans (raise _ (by nlinarith only [hs]))
  · exact (succ_pow_bound (cap_bound h)).trans (raise _ (by nlinarith only [hs]))
  · exact (succ_pow_bound hN).trans (raise _ (by nlinarith only [hs]))
  · exact (succ_pow_bound (rounds_bound h)).trans (raise _ (by nlinarith only [hs]))
  · exact (succ_pow_bound hP).trans (raise _ (by nlinarith only [hs]))
  · exact (succ_pow_bound (le_rfl : 2^(512*h+1) ≤ 2^(512*h+1))).trans
      (raise _ (by nlinarith only [hs]))

end ThreeSum.LightLocalCoverMagnitude
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


