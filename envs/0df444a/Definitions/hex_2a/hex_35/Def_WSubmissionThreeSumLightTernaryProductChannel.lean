-- Prove2me | Definitions.hex_2a.hex_35.Def_WSubmissionThreeSumLightTernaryProductChannel
-- name    : WSubmissionThreeSumLightTernaryProductChannel
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:52:58.020834+00:00
-- url     : https://prove2.me/theorems/2a359690-e90d-513e-adc4-deb16612cdd4
-- title:
--   W module Submission.ThreeSum.LightTernaryProductChannel
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_01.hex_02.Def_WSubmissionThreeSumTernaryWeightChannels
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Actual two-coordinate source channels for the fourth mixed tensor. -/
namespace ThreeSum.LightTernaryProductChannel
open Light TernaryWeightChannels

def body : Stmt := pass 6 (v 1) (v 5)
  (M (v 0 +' v 6 *' v 2 +' v 3) *' M (v 0 +' v 6 *' v 2 +' v 4))
def time (n : ℕ) : ℕ := 40*n+10

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {p src n width a b dst U : ℕ}
    (hmain : P[p]?=some body) (μ : ℕ→ℤ) (F : ℕ→ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (ha : a<width) (hb : b<width)
    (hsrc : src+n*width≤dst) (hdst : dst+n≤lim.space)
    (hread : ∀ i<n, ∀ j<width, μ (src+i*width+j)=F i j)
    (hf : ∀ i<n, ∀ j<width, |F i j|≤(U : ℤ))
    (hword : ((U : ℤ)+1)^2≤lim.word) :
    Meets lim P p d [src,n,width,a,b,dst] μ (time n)
      (fun _ ν => (∀ i<n, ν (dst+i)=F i a*F i b) ∧ SameOutside μ ν dst n) := by
  have hU : (U : ℤ)≤lim.word := by
    have hu : (0 : ℤ)≤U := by positivity
    nlinarith
  apply Meets.of_body hmain
  unfold body time
  refine Ends.pass (fun i => F i a*F i b) ?round
    ⟨fun i hi => by dsimp only; exact wrote_done hi,by ((try refine SameOn.cell ?_) <;> (intro x hx) <;> first | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (simp [] at hx <;> ((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> fail "The cell x may have changed. Each equation ν' x = ν x above comes from a promise SameOn K ν ν' whose condition holds at x. Look for the promise without an equation: its condition K x does not follow from the hypotheses."))⟩ hw hdst rfl rfl
  case round =>
    intro i hi
    have hm := Nat.mul_le_mul_right width (show i+1≤n by omega)
    simp only [Nat.add_mul,one_mul] at hm
    have hlowA : src+i*width+a<dst := by omega
    have hlowB : src+i*width+b<dst := by omega
    have hrA : wrote μ dst (fun i => F i a*F i b) i (src+i*width+a)=F i a :=
      (wrote_rest (Or.inl hlowA)).trans (hread i hi a ha)
    have hrB : wrote μ dst (fun i => F i a*F i b) i (src+i*width+b)=F i b :=
      (wrote_rest (Or.inl hlowB)).trans (hread i hi b hb)
    have hwidth : width≤lim.space := by omega
    have hwidthW : (width : ℤ)≤lim.word := (Int.ofNat_le.mpr hwidth).trans hw
    have hmulW : (i : ℤ)*(width : ℤ)≤lim.word := by
      have hh : i*width≤lim.space := by omega
      have hhZ : (i : ℤ)*(width : ℤ)≤(lim.space : ℤ) := by exact_mod_cast hh
      exact hhZ.trans hw
    have hA := abs_le.mp (hf i hi a ha)
    have hB := abs_le.mp (hf i hi b hb)
    have hprod : |F i a*F i b|≤lim.word := by
      rw [abs_mul]
      have hh := mul_le_mul (hf i hi a ha) (hf i hi b hb) (abs_nonneg _) (Int.natCast_nonneg U)
      exact hh.trans (by nlinarith [Int.natCast_nonneg U])
    have hprod' := abs_le.mp hprod
    have haddrA : ((src : ℤ)+(i : ℤ)*(width : ℤ)+(a : ℤ)).toNat=src+i*width+a := by norm_cast
    have haddrB : ((src : ℤ)+(i : ℤ)*(width : ℤ)+(b : ℤ)).toNat=src+i*width+b := by norm_cast
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul, hrA,hrB,haddrA,haddrB] <;> omega)

def program : Program := [body]

end ThreeSum.LightTernaryProductChannel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


