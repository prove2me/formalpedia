-- Prove2me | Definitions.hex_60.hex_01.Def_WSubmissionThreeSumLightTernaryEulerRow
-- name    : WSubmissionThreeSumLightTernaryEulerRow
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:27:02.109621+00:00
-- url     : https://prove2.me/theorems/60011c0f-d965-5e8c-a7bb-c679387782a8
-- title:
--   W module Submission.ThreeSum.LightTernaryEulerRow
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_83.hex_1b.Def_WSubmissionThreeSumLightTernaryWeightedSum
import Definitions.hex_60.hex_3a.Def_WSubmissionThreeSumLightTernaryDivide
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual outside-bank Euler row arithmetic

The row reads physical trinary coordinate weights and physical predecessor
addresses.  It computes their signed weighted sum with a real loop, then
performs the exact positive-denominator division with the proved logarithmic
integer procedure.  No transform value is an abstract machine operation.
-/

namespace ThreeSum.LightTernaryEulerRow

open Light

/-- Arguments: coefficient row, predecessor-index row, value base, row width,
value-range bound, positive Euler denominator, and scratch free pointer. -/
def body (pSum pDivide : ℕ) : Stmt :=
  .call pSum [v 0,v 1,v 2,v 3,v 4] 7 ;;
  .call pDivide [v 7,v 5,v 6] 0

def time (N V : ℕ) : ℕ :=
  LightTernaryWeightedSum.time N + LightTernaryDivide.time V + 100

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Correctness is from the stored predecessor values and the exact Euler
identity for the desired row.  Key-scoped bounds permit bank and memo values
to occupy separate physical regions, without copying the bank per query. -/
theorem meets {pMain pSum pDivide pNaturalDivide ws ks table N pcount Mo V fr U : ℕ}
    {q : ℤ}
    (hmain : P[pMain]? = some (body pSum pDivide))
    (hsum : P[pSum]? = some LightTernaryWeightedSum.body)
    (hdivide : P[pDivide]? = some (LightTernaryDivide.body pNaturalDivide))
    (hnatural : P[pNaturalDivide]? = some LightOutputDecodeDivide.body)
    (μ : ℕ → ℤ) (weights keys : ℕ → ℕ) (f : ℕ → ℤ)
    (F : Light.Emod.Pre lim Mo V fr)
    (hws : ws+N ≤ lim.space) (hks : ks+N ≤ lim.space)
    (htable : table+pcount ≤ lim.space)
    (hweights : ∀ i < N, μ (ws+i) = (weights i : ℤ))
    (hkeys : ∀ i < N, μ (ks+i) = (keys i : ℤ))
    (hrange : ∀ i < N, keys i < pcount)
    (hread : ∀ i < N, μ (table+keys i) = f (keys i))
    (hweight : ∀ i < N, weights i ≤ 2)
    (hvalue : ∀ i < N, |f (keys i)| ≤ U)
    (hV : 2*(N+1)*U ≤ V)
    (hEuler : LightTernaryWeightedSum.sum weights keys f N = (Mo : ℤ)*q)
    (hd : d+2 ≤ lim.depth) :
    Meets lim P pMain d [ws,ks,table,N,pcount,Mo,fr] μ (time N V)
      (fun r μ' => r=q ∧ Kept μ μ' fr) := by
  (obtain ⟨⟩ := id F)
  have hvalueWord : 2*(N+1)*(U : ℤ)+3 ≤ lim.word := by
    have hVcast : 2*(N+1)*(U : ℤ) ≤ (V : ℤ) := by exact_mod_cast hV
    omega
  have hsumCall := LightTernaryWeightedSum.meets_on_keys (d := d+1) hsum μ
    weights keys f F.space hws hks htable hweights hkeys hrange hread
    hweight hvalue hvalueWord
  have hnum : (LightTernaryWeightedSum.sum weights keys f N).natAbs ≤ V := by
    have hh := LightTernaryWeightedSum.sum_abs_le weights keys f hweight hvalue
      (j := N) le_rfl
    have hbound : 2*N*(U : ℤ) ≤ (V : ℤ) := by
      have hc : 2*N*U ≤ V := (Nat.mul_le_mul_right U (by omega : 2*N ≤ 2*(N+1))).trans hV
      exact_mod_cast hc
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh.trans hbound
  have hdivideCall := LightTernaryDivide.meets (d := d+1) hdivide hnatural μ F
    hnum hEuler (by omega)
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hsumCall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hsumCall) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightTernaryWeightedSum.time,LightTernaryDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightTernaryWeightedSum.time,LightTernaryDivide.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightTernaryWeightedSum.time,LightTernaryDivide.time] <;> omega)
    on_goal -1 => (rintro numerator ν ⟨hresult,hmem⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hdivideCall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hdivideCall) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hresult,LightTernaryWeightedSum.time,LightTernaryDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hresult,LightTernaryWeightedSum.time,LightTernaryDivide.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hresult,LightTernaryWeightedSum.time,LightTernaryDivide.time] <;> omega)
    on_goal -1 => (rintro result μ' ⟨hresult,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  exact ⟨hresult,hkeep⟩

def program : Program := [body 1 2,LightTernaryWeightedSum.body,
  LightTernaryDivide.body 3,LightOutputDecodeDivide.body]

theorem time_bound (N V : ℕ) :
    time N V ≤ 400*(N+Nat.log 2 (V+1)+3) := by
  have hd := LightTernaryDivide.time_bound V
  unfold time LightTernaryWeightedSum.time
  omega

/-- Compute a row once and write its compact memo cell. -/
def fillBody (pRow : ℕ) : Stmt :=
  .call pRow [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 8 ;;
  .store (v 7) (v 8) ;;
  .set 0 (v 8)

def fillTime (N V : ℕ) : ℕ := time N V+100

theorem fill_meets
    {pMain pRow pSum pDivide pNaturalDivide ws ks table N pcount Mo V fr U dst : ℕ}
    {q : ℤ}
    (hmain : P[pMain]? = some (fillBody pRow))
    (hrow : P[pRow]? = some (body pSum pDivide))
    (hsum : P[pSum]? = some LightTernaryWeightedSum.body)
    (hdivide : P[pDivide]? = some (LightTernaryDivide.body pNaturalDivide))
    (hnatural : P[pNaturalDivide]? = some LightOutputDecodeDivide.body)
    (μ : ℕ → ℤ) (weights keys : ℕ → ℕ) (f : ℕ → ℤ)
    (F : Light.Emod.Pre lim Mo V fr)
    (hws : ws+N ≤ lim.space) (hks : ks+N ≤ lim.space)
    (htable : table+pcount ≤ lim.space)
    (hweights : ∀ i < N, μ (ws+i) = (weights i : ℤ))
    (hkeys : ∀ i < N, μ (ks+i) = (keys i : ℤ))
    (hrange : ∀ i < N, keys i < pcount)
    (hread : ∀ i < N, μ (table+keys i) = f (keys i))
    (hweight : ∀ i < N, weights i ≤ 2)
    (hvalue : ∀ i < N, |f (keys i)| ≤ U)
    (hV : 2*(N+1)*U ≤ V)
    (hEuler : LightTernaryWeightedSum.sum weights keys f N = (Mo : ℤ)*q)
    (hdst : dst < fr) (hd : d+3 ≤ lim.depth) :
    Meets lim P pMain d [ws,ks,table,N,pcount,Mo,fr,dst] μ (fillTime N V)
      (fun r μ' => r=q ∧ μ' dst=q ∧
        ∀ a < fr, a ≠ dst → μ' a=μ a) := by
  (obtain ⟨⟩ := id F)
  have hsumAbs := LightTernaryWeightedSum.sum_abs_le weights keys f hweight hvalue
    (j := N) le_rfl
  have hnum : |LightTernaryWeightedSum.sum weights keys f N| ≤ (V : ℤ) := by
    have hc : 2*N*(U : ℤ) ≤ (V : ℤ) := by
      have hb : 2*N*U ≤ V :=
        (Nat.mul_le_mul_right U (by omega : 2*N ≤ 2*(N+1))).trans hV
      exact_mod_cast hb
    exact hsumAbs.trans hc
  have hq : |q| ≤ (V : ℤ) := by
    have hM : 1 ≤ |(Mo : ℤ)| := by
      rw [abs_of_nonneg (Int.natCast_nonneg Mo)]
      exact_mod_cast F.mod_pos
    rw [hEuler,abs_mul] at hnum
    nlinarith [abs_nonneg q]
  have hqb := abs_le.mp hq
  have hcall := meets (d := d+1) hrow hsum hdivide hnatural μ weights keys f F
    hws hks htable hweights hkeys hrange hread hweight hvalue hV hEuler (by omega)
  apply Meets.of_body hmain
  unfold fillBody fillTime
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hcall) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time,LightTernaryWeightedSum.time,LightTernaryDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [time,LightTernaryWeightedSum.time,LightTernaryDivide.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, time,LightTernaryWeightedSum.time,LightTernaryDivide.time] <;> omega)
    on_goal -1 => (rintro result ν ⟨hr,hkeep⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.storeToThen (dst) (q) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr,time,LightTernaryWeightedSum.time,LightTernaryDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr,time,LightTernaryWeightedSum.time,LightTernaryDivide.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hr,time,LightTernaryWeightedSum.time,LightTernaryDivide.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (q) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr,time,LightTernaryWeightedSum.time,LightTernaryDivide.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hr,time,LightTernaryWeightedSum.time,LightTernaryDivide.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, hr,time,LightTernaryWeightedSum.time,LightTernaryDivide.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,by simp,?_⟩
  intro a ha hne
  change Function.update ν dst q a = μ a
  rw [Function.update_of_ne hne]
  exact hkeep a ha

end ThreeSum.LightTernaryEulerRow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


