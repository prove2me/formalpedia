-- Prove2me | Definitions.hex_54.hex_0e.Def_WSubmissionThreeSumLightBruteThreeSum
-- name    : WSubmissionThreeSumLightBruteThreeSum
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:28:47.197645+00:00
-- url     : https://prove2.me/theorems/540e8293-2b44-56c4-b16d-2eab4fefb332
-- title:
--   W module Submission.ThreeSum.LightBruteThreeSum
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_cd.hex_f1.Def_WSubmissionThreeSumLightOriginalTripleScan
import Definitions.hex_34.hex_aa.Def_WSubmissionThreeSumOriginalThreeSum
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_d2.hex_65.Def_WSubmissionThreeSumApspSpecSec3Problems
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# A complete original-input solver for the finite exceptional sizes

This four-procedure program checks every original-position triple and all
three inequalities between its indices. Its time is polynomial but is not
the target subquadratic bound. It supplies the exact fallback needed before
the asymptotic parameter regime, with no hypothesis on the integer values
beyond the task's given magnitude bound.
-/

namespace ThreeSum.LightBruteThreeSum

open Light ThreeSumApsp.Spec

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def body (pScan : ℕ) : Stmt :=
  .set 4 (v 0 *' v 0 *' v 0) ;;
  .call pScan [v 2,v 0,v 4] 0

def time (n : ℕ) : ℕ := LightOriginalTripleScan.time n (n^3)+100

def need (n U : ℕ) : Need :=
  ⟨LightOriginalTripleRow.word n U,0,n^3+3⟩

def program : Program := LightOriginalTripleScan.program ++ [body 2]

theorem program_length : program.length=4 := rfl

variable {lim : Limits} {P : Program}

theorem meets {pMain pScan pRow pDivide src n U fr d : ℕ} (x : Fin n → ℤ) (μ : ℕ → ℤ)
    (hp : P[pMain]?=some (body pScan))
    (hscan : P[pScan]?=some (LightOriginalTripleScan.body pScan pRow))
    (hrow : P[pRow]?=some (LightOriginalTripleRow.body pDivide))
    (hdivide : P[pDivide]?=some LightSmallDivide.body)
    (hn : 0 < n) (hsrc : src+n ≤ fr) (H : (need n U).Ok lim fr d)
    (hread : ∀ i : Fin n, μ (src+i.val)=x i) (hbound : ∀ i, |x i| ≤ (U : ℤ)) :
    Meets lim P pMain d [n,U,src,fr] μ (time n)
      (fun r ν => (r=0 ∨ r=1) ∧ (r=1 ↔ Coloring.DistinctZeroSum x) ∧ ν=μ) := by
  have hw := H.word
  have hs := H.space
  have hspace : src+n ≤ lim.space := hsrc.trans (by have := H.cells; simp only [need,add_zero] at this; exact this)
  have hd : d+n^3+3 ≤ lim.depth := H.depth
  have hn3 : (n^3 : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by dsimp [need,LightOriginalTripleRow.word]; omega)).trans hw
  have hn2 : n*n ≤ n^3 := by
    have hh := Nat.le_mul_of_pos_right (n*n) hn
    simpa only [pow_succ,pow_zero,one_mul] using hh
  have h2Word : (n : ℤ)*(n : ℤ) ≤ lim.word :=
    (by exact_mod_cast hn2 : (n : ℤ)*(n : ℤ) ≤ (n^3 : ℤ)).trans hn3
  have h3Eq : (n : ℤ)*(n : ℤ)*(n : ℤ)=(n^3 : ℕ) := by push_cast; ring
  apply Meets.of_body hp
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (n^3 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h3Eq,LightOriginalTripleScan.time,LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [h3Eq,LightOriginalTripleScan.time,LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, h3Eq,LightOriginalTripleScan.time,LightOriginalTripleRow.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  have hc := LightOriginalTripleScan.meets (d := d+1) x μ hscan hrow hdivide hn le_rfl
    hs hspace H.word (by omega) hread hbound
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightOriginalTripleScan.time,LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightOriginalTripleScan.time,LightOriginalTripleRow.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightOriginalTripleScan.time,LightOriginalTripleRow.time] <;> omega)
    on_goal -1 => (rintro r ν ⟨hbool,hcorrect,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  exact ⟨hbool,hcorrect.trans (BruteTripleIndex.hit_complete x hn),hmem⟩

theorem poly_need : PolyNeed need := by
  refine ⟨5,3,fun n U => ?_⟩
  let B : ℕ := ((n+1)*(U+1))^3
  have hbaseN : n+1 ≤ (n+1)*(U+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hbaseU : U+1 ≤ (n+1)*(U+1) := Nat.le_mul_of_pos_left _ (by omega)
  have hbase : 1 ≤ (n+1)*(U+1) := Nat.mul_le_mul (by omega : 1 ≤ n+1) (by omega : 1 ≤ U+1)
  have hcube : (n+1)*(U+1) ≤ B := by
    have hh := Nat.le_mul_of_pos_left ((n+1)*(U+1))
      (Nat.one_le_pow 2 _ hbase)
    simpa only [B,pow_succ,pow_zero,one_mul] using hh
  have hN : n ≤ B := (by omega : n ≤ n+1).trans (hbaseN.trans hcube)
  have hU : U ≤ B := (by omega : U ≤ U+1).trans (hbaseU.trans hcube)
  have hN3 : n^3 ≤ B := Nat.pow_le_pow_left (by omega : n ≤ (n+1)*(U+1)) 3
  have h1 : 1 ≤ B := Nat.one_le_pow _ _ hbase
  have hp : polyBound 5 3 [n,U]=32*B := by simp [polyBound,B]
  rw [hp]
  simp only [need,LightOriginalTripleRow.word]
  omega

theorem solves : Solves s3Task program 3 (fun n _ => time n) need := by
  refine ⟨body 2,rfl,fun R lim d x μ fr H hok => ?_⟩
  have hp : (program++R)[3]?=some (body 2) := getElem?_append_of_eq_some (by rfl) R
  have hs : (program++R)[2]?=some (LightOriginalTripleScan.body 2 0) := getElem?_append_of_eq_some (by rfl) R
  have hr : (program++R)[0]?=some (LightOriginalTripleRow.body 1) := getElem?_append_of_eq_some (by rfl) R
  have hv : (program++R)[1]?=some LightSmallDivide.body := getElem?_append_of_eq_some (by rfl) R
  have hh := meets (P := program++R) (pMain := 3) (d := d) (vecOf x.N x.X) μ hp hs hr hv
    H.N_pos H.below hok (OriginalThreeSum.task_read H) (OriginalThreeSum.task_bound H)
  obtain ⟨b,hb,he⟩ := hh.mono le_rfl (fun r ν ⟨hbool,hcorrect,hmem⟩ =>
    OriginalThreeSum.task_post (x := x) (μ := μ) (ν := ν) (fr := fr)
      hbool hcorrect (by subst ν; exact SameOn.refl))
  have heq : b=body 2 := Option.some.inj (hb.symm.trans hp)
  subst b
  exact he

end ThreeSum.LightBruteThreeSum
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


