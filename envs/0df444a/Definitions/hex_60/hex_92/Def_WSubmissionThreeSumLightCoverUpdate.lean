-- Prove2me | Definitions.hex_60.hex_92.Def_WSubmissionThreeSumLightCoverUpdate
-- name    : WSubmissionThreeSumLightCoverUpdate
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:10:26.468756+00:00
-- url     : https://prove2.me/theorems/609284ae-9879-5fc6-95d6-27f4dbbb391c
-- title:
--   W module Submission.ThreeSum.LightCoverUpdate
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! # Removing the targets covered by the selected candidate -/

namespace ThreeSum.LightCoverUpdate

open Light

def body : Stmt :=
  pass 3 (v 2) (v 1)
    (M (v 1 +' v 3) *' (k 1 -' M (v 0 +' v 3)))

def time (n : ℕ) : ℕ := 26*n+6

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {p : ℕ} (hp : P[p]? = some body)
    {μ : ℕ → ℤ} {row activePtr n : ℕ} (cover active : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hrow : row+n ≤ lim.space) (hactive : activePtr+n ≤ lim.space)
    (hsep : Apart row n activePtr n)
    (hread : ∀ j < n, μ (row+j) = (cover j : ℤ))
    (hreadActive : ∀ j < n, μ (activePtr+j) = (active j : ℤ))
    (hcover : ∀ j < n, cover j ≤ 1) (hact : ∀ j < n, active j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim P p d [row,activePtr,n] μ (time n)
      (fun _ μ' => (∀ j < n, μ' (activePtr+j) = ((active j*(1-cover j) : ℕ) : ℤ)) ∧
        SameOutside μ μ' activePtr n) := by
  have he (j : ℕ) (hj : j < n) :
      ((active j*(1-cover j) : ℕ) : ℤ) = (active j : ℤ)*(1-(cover j : ℤ)) := by
    rw [Nat.cast_mul,Nat.cast_sub (hcover j hj)]
    norm_num
  refine Meets.of_body hp (Ends.pass
    (fun j => (active j : ℤ)*(1-(cover j : ℤ))) (fun j hj => ?_)
    ⟨fun j hj => (wrote_done (μ := μ) (dst := activePtr)
      (f := fun j => (active j : ℤ)*(1-(cover j : ℤ))) hj).trans (he j hj).symm,by ((try refine SameOn.cell ?_) <;> (intro x hx) <;> first | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (simp [] at hx <;> ((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> omega) | (((repeat ((with_reducible rename SameOn _ _ _ => h) <;> (try have := h x (by omega)) <;> revert h)) <;> intros <;> try simp only [Function.update_apply, wrote] at *) <;> fail "The cell x may have changed. Each equation ν' x = ν x above comes from a promise SameOn K ν ν' whose condition holds at x. Look for the promise without an equation: its condition K x does not follow from the hypotheses."))⟩ hw hactive rfl rfl
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))))
  have hr : wrote μ activePtr (fun j => (active j : ℤ)*(1-(cover j : ℤ))) j (row+j) = μ (row+j) :=
    wrote_rest (by omega)
  have ha : wrote μ activePtr (fun j => (active j : ℤ)*(1-(cover j : ℤ))) j (activePtr+j) = μ (activePtr+j) :=
    wrote_rest (by omega)
  have hrc := hread j hj
  have hac := hreadActive j hj
  have hc := hcover j hj
  have hav := hact j hj
  have hcZ : (0 : ℤ) ≤ 1-(cover j : ℤ) ∧ 1-(cover j : ℤ) ≤ 1 := by omega
  have hpZ : (0 : ℤ) ≤ (active j : ℤ)*(1-(cover j : ℤ)) ∧
      (active j : ℤ)*(1-(cover j : ℤ)) ≤ 1 := by
    constructor
    · exact mul_nonneg (Int.natCast_nonneg _) hcZ.1
    · exact (mul_le_mul (by exact_mod_cast hav : (active j : ℤ) ≤ 1) hcZ.2 hcZ.1 (by norm_num)).trans (by norm_num)
  (focus
    try have := Std.space_le (by assumption)
    try have := Std.const_le (by assumption)
    simp [Limits.Addr, abs_le, -abs_mul, hr,ha,hrc,hac] <;> omega)

def program : Program := [body]

theorem program_meets
    {μ : ℕ → ℤ} {row activePtr n : ℕ} (cover active : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hrow : row+n ≤ lim.space) (hactive : activePtr+n ≤ lim.space)
    (hsep : Apart row n activePtr n)
    (hread : ∀ j < n, μ (row+j) = (cover j : ℤ))
    (hreadActive : ∀ j < n, μ (activePtr+j) = (active j : ℤ))
    (hcover : ∀ j < n, cover j ≤ 1) (hact : ∀ j < n, active j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim program 0 d [row,activePtr,n] μ (time n)
      (fun _ μ' => (∀ j < n, μ' (activePtr+j) = ((active j*(1-cover j) : ℕ) : ℤ)) ∧
        SameOutside μ μ' activePtr n) :=
  meets rfl cover active hw hrow hactive hsep hread hreadActive hcover hact hword

end ThreeSum.LightCoverUpdate
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


