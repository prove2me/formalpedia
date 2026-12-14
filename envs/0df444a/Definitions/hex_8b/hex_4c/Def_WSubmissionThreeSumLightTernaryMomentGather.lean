-- Prove2me | Definitions.hex_8b.hex_4c.Def_WSubmissionThreeSumLightTernaryMomentGather
-- name    : WSubmissionThreeSumLightTernaryMomentGather
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:37:20.995618+00:00
-- url     : https://prove2.me/theorems/8b4c2506-9ac7-5984-b418-1bc9c58bb617
-- title:
--   W module Submission.ThreeSum.LightTernaryMomentGather
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Actual column gathering from the channel-major wanted-query matrix. -/
namespace ThreeSum.LightTernaryMomentGather
open Light

/-- Arguments: matrix, wanted-count, wanted-row, scratch, moment-count. -/
def body : Stmt := pass 5 (v 4) (v 3) (M (v 0 +' v 5 *' v 1 +' v 2))
def time (terms : ℕ) : ℕ := 30*terms+10

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {p matrix count row scratch terms U : ℕ}
    (hmain : P[p]?=some body) (μ : ℕ→ℤ) (M : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hr : row<count)
    (hbefore : matrix+terms*count≤scratch) (hspace : scratch+terms≤lim.space)
    (hread : ∀ k<terms, μ (matrix+k*count+row)=M k)
    (hbound : ∀ k<terms, |M k|≤(U : ℤ)) (hword : (U : ℤ)≤lim.word) :
    Meets lim P p d [matrix,count,row,scratch,terms] μ (time terms)
      (fun _ ν => (∀ k<terms, ν (scratch+k)=M k) ∧ SameOutside μ ν scratch terms) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.pass M ?round
    ⟨fun k hk => by dsimp only; exact wrote_done hk,by ((try refine SameOn.cell ?_) <;> (intro x hx) <;> first | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (simp [] at hx <;> ((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> fail "The cell x may have changed. Each equation ν' x = ν x above comes from a promise SameOn K ν ν' whose condition holds at x. Look for the promise without an equation: its condition K x does not follow from the hypotheses."))⟩ hw hspace rfl rfl
  case round =>
    intro k hk
    have hm := Nat.mul_le_mul_right count (show k+1≤terms by omega)
    simp only [Nat.add_mul,one_mul] at hm
    have haddr : matrix+k*count+row<scratch := by omega
    have hcur : wrote μ scratch M k (matrix+k*count+row)=M k :=
      (wrote_rest (Or.inl haddr)).trans (hread k hk)
    have hC : (count : ℤ)≤lim.word := by
      have hh : count≤lim.space := by omega
      exact (Int.ofNat_le.mpr hh).trans hw
    have hmul : (k : ℤ)*(count : ℤ)≤lim.word := by
      have hh : k*count≤lim.space := by omega
      have hhZ : (k : ℤ)*(count : ℤ)≤(lim.space : ℤ) := by exact_mod_cast hh
      exact hhZ.trans hw
    have hval := abs_le.mp (hbound k hk)
    have hnat : ((matrix : ℤ)+(k : ℤ)*(count : ℤ)+(row : ℤ)).toNat=matrix+k*count+row := by norm_cast
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul, hcur,hnat] <;> omega)

def program : Program := [body]

end ThreeSum.LightTernaryMomentGather
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


