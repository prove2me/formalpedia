-- Prove2me | Definitions.hex_2f.hex_d4.Def_WSubmissionThreeSumLightTernaryMomentAccumulate
-- name    : WSubmissionThreeSumLightTernaryMomentAccumulate
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:51:30.281293+00:00
-- url     : https://prove2.me/theorems/2fd496a6-b318-52fd-8806-8abe9efed5e4
-- title:
--   W module Submission.ThreeSum.LightTernaryMomentAccumulate
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Costed zeroing and signed channel accumulation for the moment matrix. -/
namespace ThreeSum.LightTernaryMomentAccumulate
open Light

def body : Stmt := pass 3 (v 2) (v 0)
  (M (v 0 +' v 3) +' M (v 1 +' v 3))

def time (count : ℕ) : ℕ := 24*count+10

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {p dst src count U : ℕ}
    (hmain : P[p]?=some body) (μ : ℕ→ℤ) (accum channel : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word)
    (hdst : dst+count≤lim.space) (hsrc : src+count≤lim.space)
    (hsep : LightArray.SourceSafe src dst count)
    (haccum : ∀ i<count, μ (dst+i)=accum i)
    (hchannel : ∀ i<count, μ (src+i)=channel i)
    (hbounded : ∀ i<count, |accum i|≤(U : ℤ) ∧ |channel i|≤(U : ℤ))
    (hword : 2*(U : ℤ)≤lim.word) :
    Meets lim P p d [dst,src,count] μ (time count)
      (fun _ ν => (∀ i<count, ν (dst+i)=accum i+channel i) ∧ SameOutside μ ν dst count) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.pass (fun i => accum i+channel i) ?round
    ⟨fun i hi => by dsimp only; exact wrote_done hi,by ((try refine SameOn.cell ?_) <;> (intro x hx) <;> first | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (simp [] at hx <;> ((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> fail "The cell x may have changed. Each equation ν' x = ν x above comes from a promise SameOn K ν ν' whose condition holds at x. Look for the promise without an equation: its condition K x does not follow from the hypotheses."))⟩ hw hdst rfl rfl
  case round =>
    intro i hi
    have hrA := LightArray.source_read (μ := μ)
      (f := fun i => accum i+channel i) (show LightArray.SourceSafe dst dst count from Or.inl rfl) hi
    have hrB := LightArray.source_read (μ := μ)
      (f := fun i => accum i+channel i) hsep hi
    have hA := haccum i hi
    have hB := hchannel i hi
    have hbounds := hbounded i hi
    have hU : (U : ℤ)≤lim.word := by omega
    have hsum : |accum i+channel i|≤lim.word :=
      (abs_add_le _ _).trans ((add_le_add hbounds.1 hbounds.2).trans (by omega))
    have hs := abs_le.mp hsum
    have ha := abs_le.mp hbounds.1
    have hb := abs_le.mp hbounds.2
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul, hrA,hrB,hA,hB] <;> omega)

theorem zero_meets {p matrix terms count : ℕ}
    (hmain : P[p]?=some fillBody) (μ : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hspace : matrix+terms*count≤lim.space) :
    Meets lim P p d [matrix,terms*count,0] μ (fillTime (terms*count))
      (fun _ ν => (∀ k<terms, ∀ i<count, ν (matrix+k*count+i)=0) ∧
        SameOutside μ ν matrix (terms*count)) := by
  apply (fill_meets hmain hw hspace).mono (by omega)
  rintro r ν ⟨hseg,hkeep⟩
  refine ⟨?_,hkeep⟩
  intro k hk i hi
  have hm := Nat.mul_le_mul_right count (show k+1≤terms by omega)
  simp only [Nat.add_mul,one_mul] at hm
  have hj : k*count+i<terms*count := by omega
  have hv := hseg (k*count+i) (by simpa using hj)
  simpa [List.getElem_replicate,Nat.add_assoc] using hv

/-- An accumulation writes one matrix row and preserves every other row,
including rows already completed by earlier channels. -/
theorem other_row_kept {μ ν : ℕ→ℤ} {matrix count k l : ℕ}
    (hkeep : SameOutside μ ν (matrix+k*count) count) (hkl : k≠l) :
    ∀ i<count, ν (matrix+l*count+i)=μ (matrix+l*count+i) := by
  intro i hi
  apply hkeep
  by_cases hlk : l<k
  · left
    have hm := Nat.mul_le_mul_right count (show l+1≤k by omega)
    simp only [Nat.add_mul,one_mul] at hm
    omega
  · right
    have hm := Nat.mul_le_mul_right count (show k+1≤l by omega)
    simp only [Nat.add_mul,one_mul] at hm
    omega

def program : Program := [body,fillBody]

end ThreeSum.LightTernaryMomentAccumulate
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


