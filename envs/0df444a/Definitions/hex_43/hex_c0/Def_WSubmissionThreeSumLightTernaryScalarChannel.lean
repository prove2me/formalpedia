-- Prove2me | Definitions.hex_43.hex_c0.Def_WSubmissionThreeSumLightTernaryScalarChannel
-- name    : WSubmissionThreeSumLightTernaryScalarChannel
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T10:51:04.874823+00:00
-- url     : https://prove2.me/theorems/43c0c997-dfab-5d09-a6e0-f70bbbabcf36
-- title:
--   W module Submission.ThreeSum.LightTernaryScalarChannel
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_01.hex_02.Def_WSubmissionThreeSumTernaryWeightChannels
import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Fixed signed polynomial weights are initialized from original source cells. -/
namespace ThreeSum.LightTernaryScalarChannel
open Light LightFixedArithmetic TernaryWeightChannels

def atoms : ℕ→Expr := fun _ => M (v 0 +' v 3)
def body (e : Circuit) : Stmt := pass 3 (v 1) (v 2) (e.compile atoms)
def time (e : Circuit) (n : ℕ) : ℕ := n*((e.compile atoms).cost+12)+6

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets (e : Circuit) {p src n dst U : ℕ}
    (hmain : P[p]?=some (body e)) (μ : ℕ→ℤ) (f : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hsrc : src+n≤lim.space) (hdst : dst+n≤lim.space)
    (hsep : LightArray.SourceSafe src dst n)
    (hread : ∀ i<n, μ (src+i)=f i) (hf : ∀ i<n, |f i|≤(U : ℤ))
    (hword : max (U : ℤ) (e.bound U)≤lim.word) :
    Meets lim P p d [src,n,dst] μ (time e n)
      (fun _ ν => (∀ i<n, ν (dst+i)=e.eval (fun _ => f i)) ∧ SameOutside μ ν dst n) := by
  have hU : (U : ℤ)≤lim.word := (le_max_left _ _).trans hword
  have he : e.bound U≤lim.word := (le_max_right _ _).trans hword
  apply Meets.of_body hmain
  unfold body time
  refine Ends.pass (fun i => e.eval (fun _ => f i)) ?round
    ⟨fun i hi => by dsimp only; exact wrote_done hi,by ((try refine SameOn.cell ?_) <;> (intro x hx) <;> first | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (simp [] at hx <;> ((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> fail "The cell x may have changed. Each equation ν' x = ν x above comes from a promise SameOn K ν ν' whose condition holds at x. Look for the promise without an equation: its condition K x does not follow from the hypotheses."))⟩ hw hdst rfl rfl
  case round =>
    intro j hj
    let σ : State := ⟨Function.update (frame [src,n,dst]) 3 (j : ℤ),
      wrote μ dst (fun i => e.eval (fun _ => f i)) j⟩
    have hr := LightArray.source_read (μ := μ) (f := fun i => e.eval (fun _ => f i)) hsep hj
    have hv := hread j hj
    have hf' := abs_le.mp (hf j hj)
    have hsa : ∀ i, (atoms i).Safe lim σ := by
      intro i
      dsimp [σ,atoms]
      (focus
        try have := Std.space_le (by assumption)
        try have := Std.const_le (by assumption)
        simp [Limits.Addr, abs_le, -abs_mul, hr,hv] <;> omega)
    have hva : ∀ i, (atoms i).val σ=f j := by
      intro i
      dsimp [σ,atoms]
      (focus
        try have := Std.space_le (by assumption)
        try have := Std.const_le (by assumption)
        simp [Limits.Addr, abs_le, -abs_mul, hr,hv] <;> omega)
    have hbounds : ∀ i, |(atoms i).val σ|≤(U : ℤ) := by intro i; rw [hva]; exact hf j hj
    refine ⟨Circuit.compile_safe e atoms σ (Int.natCast_nonneg U) hsa hbounds he,?_⟩
    rw [Circuit.compile_val]
    apply congrArg (fun x : ℕ→ℤ => e.eval x)
    funext i
    exact hva i

theorem fixed_polynomial_word_bound (e : Circuit) (U : ℕ) :
    max (U : ℤ) (e.bound U)≤(e.coefficient+1)*((U : ℤ)+1)^(e.degree+1) := by
  have hU : (0 : ℤ)≤U := by positivity
  have hb : (1 : ℤ)≤U+1 := by omega
  have hc := e.coefficient_pos
  have hp : ((U : ℤ)+1)^e.degree≤((U : ℤ)+1)^(e.degree+1) :=
    pow_le_pow_right₀ hb (by omega)
  have hp1 : (U : ℤ)+1≤((U : ℤ)+1)^(e.degree+1) := by
    simpa using (pow_le_pow_right₀ hb (show 1≤e.degree+1 by omega))
  have hpow0 : (0 : ℤ)≤((U : ℤ)+1)^(e.degree+1) := by positivity
  apply max_le
  · nlinarith
  · exact (e.bound_polynomial hU).trans
      ((mul_le_mul_of_nonneg_left hp (by omega)).trans (by nlinarith))

theorem power_meets {k p src n dst U : ℕ}
    (hmain : P[p]?=some (body (scalarPower k))) (μ : ℕ→ℤ) (f : ℕ→ℤ)
    (hw : (lim.space : ℤ)≤lim.word) (hsrc : src+n≤lim.space) (hdst : dst+n≤lim.space)
    (hsep : LightArray.SourceSafe src dst n)
    (hread : ∀ i<n, μ (src+i)=f i) (hf : ∀ i<n, |f i|≤(U : ℤ))
    (hword : max (U : ℤ) ((scalarPower k).bound U)≤lim.word) :
    Meets lim P p d [src,n,dst] μ (time (scalarPower k) n)
      (fun _ ν => (∀ i<n, ν (dst+i)=(f i)^k) ∧ SameOutside μ ν dst n) := by
  simpa only [scalarPower_eval] using meets (scalarPower k) hmain μ f hw hsrc hdst hsep hread hf hword

def program (e : Circuit) : Program := [body e]

end ThreeSum.LightTernaryScalarChannel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


