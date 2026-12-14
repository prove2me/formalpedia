-- Prove2me | Definitions.hex_2d.hex_73.Def_WSubmissionThreeSumLightMinimum
-- name    : WSubmissionThreeSumLightMinimum
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T07:33:23.481851+00:00
-- url     : https://prove2.me/theorems/2d734708-e4c1-5c16-a8c1-0222bbd45c6a
-- title:
--   W module Submission.ThreeSum.LightMinimum
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_fe.hex_42.Def_WSubmissionThreeSumLightArray
import Definitions.hex_29.hex_0b.Def_WSubmissionThreeSumBalancing
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# A finite array minimum scan in the benchmark language

The selected index is a deterministic left-to-right minimum. Its value
can therefore instantiate the exact mean bound for offset balancing.
-/

namespace ThreeSum.LightMinimum

open Light

def least (f : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if f n < f (least f n) then n else least f n

theorem least_lt (f : ℕ → ℤ) {n : ℕ} (hn : 0 < n) : least f n < n := by
  induction n with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero => simp [least]
      | succ n =>
          have h := ih (by omega)
          unfold least
          split <;> omega

theorem least_lt_of_le (f : ℕ → ℤ) {j n : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    least f j < n := by
  by_cases h : j = 0
  · simp [h, least, hn]
  · exact (least_lt f (by omega)).trans_le hj

theorem least_value_le (f : ℕ → ℤ) (n i : ℕ) (hi : i < n) :
    f (least f n) ≤ f i := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases h : f n < f (least f n)
      · rw [least, if_pos h]
        by_cases hin : i < n
        · exact h.le.trans (ih hin)
        · have he : i = n := by omega
          simp [he]
      · rw [least, if_neg h]
        by_cases hin : i < n
        · exact ih hin
        · have he : i = n := by omega
          simpa only [he] using le_of_not_gt h

def scanBody : Stmt :=
  .ite (M (v 0 +' v 3) <' M (v 0 +' v 2)) (.set 2 (v 3)) .skip

def body : Stmt :=
  .set 2 (k 0) ;;
  .for 3 (v 1) scanBody ;;
  .set 0 (v 2)

def time (n : ℕ) : ℕ := 32*n + 20

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {p : ℕ} (hp : P[p]? = some body)
    {μ : ℕ → ℤ} {src n : ℕ} (f : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hn : 0 < n)
    (hsrc : src+n ≤ lim.space)
    (hread : ∀ i < n, μ (src+i) = f i) :
    Meets lim P p d [src, n] μ (time n)
      fun r μ' => r = (least f n : ℤ) ∧ μ' = μ := by
  apply Meets.of_body hp
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := 28*n+6)
    (Q := fun σ => σ = ⟨frame [(src : ℤ), n, least f n, n], μ⟩)
    (fun j σ => σ = ⟨frame [(src : ℤ), n, least f j, j], μ⟩) n 20
    ?_ ?_ ?_ ?_ (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?_
  · simp [least, update_frame_setLocal]
  · rintro j _ hj _ rfl
    have hbest : least f j < n := least_lt_of_le f hn (by omega)
    have hjread := hread j hj
    have hbread := hread (least f j) hbest
    unfold scanBody
    refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by (focus
                                                            try have := Std.space_le (by assumption)
                                                            try have := Std.const_le (by assumption)
                                                            simp [Limits.Addr, abs_le, -abs_mul] <;> omega))
    · have hcmp : f j < f (least f j) := by simpa [hjread, hbread] using hc
      refine Ends.setLast ?_ (hs := by (focus
                                         try have := Std.space_le (by assumption)
                                         try have := Std.const_le (by assumption)
                                         simp [Limits.Addr, abs_le, -abs_mul] <;> omega)) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
      simp [least, hcmp, update_frame_setLocal]
    · have hcmp : ¬ f j < f (least f j) := by simpa [hjread, hbread] using hc
      apply Ends.skip
      simp [least, hcmp, update_frame_setLocal]
  · intro σ hcounter hshape
    exact hshape
  · rintro j _ hj _ rfl
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  · intro σ hshape
    rw [hshape]
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (least f n) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl, rfl⟩

end ThreeSum.LightMinimum
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


