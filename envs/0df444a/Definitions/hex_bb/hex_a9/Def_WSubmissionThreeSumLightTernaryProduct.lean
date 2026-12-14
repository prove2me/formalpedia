-- Prove2me | Definitions.hex_bb.hex_a9.Def_WSubmissionThreeSumLightTernaryProduct
-- name    : WSubmissionThreeSumLightTernaryProduct
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:20:18.156813+00:00
-- url     : https://prove2.me/theorems/bba90221-b6d3-5510-9524-61306b7f1921
-- title:
--   W module Submission.ThreeSum.LightTernaryProduct
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Actual pointwise product of the two compressed source banks -/

namespace ThreeSum.LightTernaryProduct

open Light ThreeSum.LightArray

def body : Stmt :=
  pass 4 (v 3) (v 2) (M (v 0 +' v 4) *' M (v 1 +' v 4))

def time (n : ℕ) : ℕ := 24*n+10

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {p a b dst n U V : ℕ} (hprog : P[p]? = some body)
    (μ : ℕ → ℤ) (hw : (lim.space : ℤ) ≤ lim.word)
    (ha : a+n ≤ lim.space) (hb : b+n ≤ lim.space) (hdst : dst+n ≤ lim.space)
    (hsepA : SourceSafe a dst n) (hsepB : SourceSafe b dst n)
    (hA : ∀ j < n, |μ (a+j)| ≤ U) (hB : ∀ j < n, |μ (b+j)| ≤ V)
    (hword : (U : ℤ)*(V : ℤ) ≤ lim.word) :
    Meets lim P p d [a,b,dst,n] μ (time n)
      (fun _ μ' => (∀ j < n, μ' (dst+j) = μ (a+j)*μ (b+j)) ∧
        SameOutside μ μ' dst n) := by
  apply Meets.of_body hprog
  unfold body time
  refine Ends.pass (fun j => μ (a+j)*μ (b+j)) (fun j hj => ?_)
    ⟨fun j hj => wrote_done (f := fun j => μ (a+j)*μ (b+j)) hj,
      by ((try refine SameOn.cell ?_) <;> (intro x hx) <;> first | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (simp [] at hx <;> ((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> fail "The cell x may have changed. Each equation ν' x = ν x above comes from a promise SameOn K ν ν' whose condition holds at x. Look for the promise without an equation: its condition K x does not follow from the hypotheses."))⟩ hw hdst rfl rfl
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  have hrA := source_read (μ := μ) (f := fun j => μ (a+j)*μ (b+j)) hsepA hj
  have hrB := source_read (μ := μ) (f := fun j => μ (a+j)*μ (b+j)) hsepB hj
  have hprod : |μ (a+j)*μ (b+j)| ≤ (U : ℤ)*(V : ℤ) := by
    rw [abs_mul]
    exact mul_le_mul (hA j hj) (hB j hj) (abs_nonneg _) (Int.natCast_nonneg _)
  have hbounds := abs_le.mp (hprod.trans hword)
  (focus
    try have := Std.space_le (by assumption)
    try have := Std.const_le (by assumption)
    simp [Limits.Addr, abs_le, -abs_mul, hrA,hrB] <;> omega)

def program : Program := [body]

end ThreeSum.LightTernaryProduct
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


