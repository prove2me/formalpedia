-- Prove2me | Definitions.hex_1c.hex_5f.Def_WSubmissionThreeSumLightPolynomialQuotientCheck
-- name    : WSubmissionThreeSumLightPolynomialQuotientCheck
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:16:29.449471+00:00
-- url     : https://prove2.me/theorems/1c5fc2a0-0d33-5d9e-940c-25aeba44a676
-- title:
--   W module Submission.ThreeSum.LightPolynomialQuotientCheck
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_e6.hex_61.Def_WSubmissionThreeSumLightPolynomialProductArray
import Definitions.hex_14.hex_90.Def_WSubmissionThreeSumLightPolynomialProductCheck
import Definitions.hex_8c.hex_c9.Def_WSubmissionThreeSumLightPrimeAddArray
import Definitions.hex_ba.hex_ac.Def_WSubmissionThreeSumApspLangTactics
import Definitions.hex_6a.hex_7b.Def_WSubmissionThreeSumApspLangRegions
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

namespace ThreeSum.LightPolynomialQuotientCheck
open Light
set_option maxHeartbeats 3000000

/-- Check `x*y = h*f+r` coefficient by coefficient over Fp. -/
def body (pProduct pAdd pCheck : ℕ) : Stmt :=
  .set 9 (k 2 *' v 5) ;;
  .call pProduct [v 2,v 3,v 5,v 5 +' k 1,v 9,v 6,v 7] 10 ;;
  .call pAdd [v 7,v 4,v 8,v 9,v 6] 10 ;;
  .call pCheck [v 0,v 1,v 8,v 5,v 5,v 9,v 6] 0

def expected (p d : ℕ) (h f r : ℕ → ℕ) (i : ℕ) : ℕ :=
  (LightPolynomialCoefficient.coefficient p h f d (d+1) i+r i)%p

def time (d p : ℕ) : ℕ := LightPolynomialProductArray.time d p (2*d)+
  LightPrimeAddArray.time (2*d) p+LightPolynomialProductCheck.time d p (2*d)+100

def word (d p : ℕ) : ℕ := 100*((d+2)*(p+1)^2+4*d+p+20)

structure Procs (P : Program) (main : ℕ) where
  product : ℕ
  add : ℕ
  check : ℕ
  coefficient : ℕ
  raw : ℕ
  digit : ℕ
  divide : ℕ
  mulAdd : ℕ
  mainBody : P[main]?=some (body product add check)
  productBody : P[product]?=some (LightPolynomialProductArray.body coefficient)
  addBody : P[add]?=some (LightPrimeAddArray.body mulAdd)
  checkBody : P[check]?=some (LightPolynomialProductCheck.body coefficient)
  coefficientBody : P[coefficient]?=some (LightPolynomialCoefficient.reducedBody raw digit)
  rawBody : P[raw]?=some LightPolynomialCoefficient.body
  digitBody : P[digit]?=some (LightRadixDigit.body divide)
  divideBody : P[divide]?=some LightSmallDivide.body
  mulAddBody : P[mulAdd]?=some (LightPrimeCoefficient.mulAddBody divide)

variable {lim : Limits} {P : Program} {depth : ℕ}

theorem Procs.meets {main aBase bBase hBase fBase rBase productWork sumWork d p : ℕ}
    (S : Procs P main) (μ : ℕ → ℤ) (x y h f r : ℕ → ℕ)
    (hw : (lim.space : ℤ)≤lim.word) (hd : depth+3<lim.depth) (hp : 1<p)
    (ha : aBase+d≤productWork) (hb : bBase+d≤productWork)
    (hh : hBase+d≤productWork) (hf : fBase+(d+1)≤productWork)
    (hr : rBase+2*d≤productWork) (hprod : productWork+2*d≤sumWork)
    (hspace : sumWork+2*d≤lim.space)
    (hxRead : ∀ i<d, μ (aBase+i)=(x i : ℤ))
    (hyRead : ∀ i<d, μ (bBase+i)=(y i : ℤ))
    (hhRead : ∀ i<d, μ (hBase+i)=(h i : ℤ))
    (hfRead : ∀ i<d+1, μ (fBase+i)=(f i : ℤ))
    (hrRead : ∀ i<2*d, μ (rBase+i)=(r i : ℤ))
    (hxBound : ∀ i<d, x i<p) (hyBound : ∀ i<d, y i<p)
    (hhBound : ∀ i<d, h i<p) (hfBound : ∀ i<d+1, f i<p)
    (hrBound : ∀ i<2*d, r i<p)
    (hword : (word d p : ℤ)≤lim.word) :
    Meets lim P main depth [aBase,bBase,hBase,fBase,rBase,d,p,productWork,sumWork] μ (time d p)
      (fun z ν => z=LightPolynomialProductCheck.flag p x y (expected p d h f r) d d (2*d) ∧
        Kept μ ν productWork) := by
  have hbudget (z : ℕ) (hz : z≤word d p) : (z : ℤ)≤lim.word :=
    (Int.ofNat_le.mpr hz).trans hword
  have hcommon : 20*((d+1)*(p+1)^2+2*d+(d+1)+10)≤word d p := by
    unfold word
    have hpow := Nat.zero_le ((p+1)^2)
    nlinarith
  have hwprod := hbudget _ hcommon
  have hwcheck := hbudget (20*((d+1)*(p+1)^2+2*d+d+10)) (by omega)
  have hwadd : (LightPrimeCoefficient.word p : ℤ)≤lim.word := by
    apply hbudget
    unfold LightPrimeCoefficient.word word
    have hh : (p+1)^2≤(d+2)*(p+1)^2 := Nat.le_mul_of_pos_left _ (by omega)
    nlinarith
  have hdWord := hbudget d (by unfold word; omega)
  have htwoDWord := hbudget (2*d) (by unfold word; omega)
  have hpWord := hbudget p (by unfold word; omega)
  have hsuccWord := hbudget (d+1) (by unfold word; omega)
  have h2 : (2 : ℤ)≤lim.word := hbudget 2 (by unfold word; omega)
  apply Meets.of_body S.mainBody
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (2*d : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightPolynomialProductArray.time,LightPrimeAddArray.time,LightPolynomialProductCheck.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightPolynomialProductArray.time,LightPrimeAddArray.time,LightPolynomialProductCheck.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightPolynomialProductArray.time,LightPrimeAddArray.time,LightPolynomialProductCheck.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightPolynomialProductArray.meets (depth := depth+1) S.productBody S.coefficientBody S.rawBody S.digitBody S.divideBody μ h f hw (by omega) hh hf (by omega) hhRead hfRead hhBound hfBound hwprod _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightPolynomialProductArray.meets (depth := depth+1) S.productBody S.coefficientBody S.rawBody S.digitBody S.divideBody μ h f hw (by omega) hh hf (by omega) hhRead hfRead hhBound hfBound hwprod) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightPolynomialProductArray.time,LightPrimeAddArray.time,LightPolynomialProductCheck.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightPolynomialProductArray.time,LightPrimeAddArray.time,LightPolynomialProductCheck.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightPolynomialProductArray.time,LightPrimeAddArray.time,LightPolynomialProductCheck.time] <;> omega)
    on_goal -1 => (rintro v₁ μ₁ ⟨productValues,keep₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have rValues (i : ℕ) (hi : i<2*d) : μ₁ (rBase+i)=(r i : ℤ) :=
    (keep₁ _ (Or.inl (by omega))).trans (hrRead i hi)
  have productBound (i : ℕ) (_hi : i<2*d) :
      LightPolynomialCoefficient.coefficient p h f d (d+1) i<p := Nat.mod_lt _ (by omega)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightPrimeAddArray.meets (depth := depth+1) S.addBody S.mulAddBody S.divideBody μ₁ (fun i => LightPolynomialCoefficient.coefficient p h f d (d+1) i) r hw (by omega) hp hprod (by omega) hspace productValues rValues productBound hrBound hwadd _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightPrimeAddArray.meets (depth := depth+1) S.addBody S.mulAddBody S.divideBody μ₁ (fun i => LightPolynomialCoefficient.coefficient p h f d (d+1) i) r hw (by omega) hp hprod (by omega) hspace productValues rValues productBound hrBound hwadd) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightPolynomialProductArray.time,LightPrimeAddArray.time,LightPolynomialProductCheck.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightPolynomialProductArray.time,LightPrimeAddArray.time,LightPolynomialProductCheck.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightPolynomialProductArray.time,LightPrimeAddArray.time,LightPolynomialProductCheck.time] <;> omega)
    on_goal -1 => (rintro v₂ μ₂ ⟨sumValues,keep₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have xValues (i : ℕ) (hi : i<d) : μ₂ (aBase+i)=(x i : ℤ) := by
    rw [keep₂ _ (Or.inl (by omega)),keep₁ _ (Or.inl (by omega)),hxRead i hi]
  have yValues (i : ℕ) (hi : i<d) : μ₂ (bBase+i)=(y i : ℤ) := by
    rw [keep₂ _ (Or.inl (by omega)),keep₁ _ (Or.inl (by omega)),hyRead i hi]
  have expectedValues (i : ℕ) (hi : i<2*d) : μ₂ (sumWork+i)=(expected p d h f r i : ℤ) := sumValues i hi
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (LightPolynomialProductCheck.meets (depth := depth+1) S.checkBody S.coefficientBody S.rawBody S.digitBody S.divideBody μ₂ x y (expected p d h f r) hw (by omega) (by omega) (by omega) hspace xValues yValues expectedValues hxBound hyBound hwcheck _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (LightPolynomialProductCheck.meets (depth := depth+1) S.checkBody S.coefficientBody S.rawBody S.digitBody S.divideBody μ₂ x y (expected p d h f r) hw (by omega) (by omega) (by omega) hspace xValues yValues expectedValues hxBound hyBound hwcheck) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightPolynomialProductArray.time,LightPrimeAddArray.time,LightPolynomialProductCheck.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightPolynomialProductArray.time,LightPrimeAddArray.time,LightPolynomialProductCheck.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightPolynomialProductArray.time,LightPrimeAddArray.time,LightPolynomialProductCheck.time] <;> omega)
    on_goal -1 => (rintro z ν ⟨hz,hν⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  subst ν
  refine ⟨hz,?_⟩
  intro i hi
  change μ₂ i=μ i
  rw [keep₂ _ (Or.inl (by omega)),keep₁ _ (Or.inl hi)]

end ThreeSum.LightPolynomialQuotientCheck
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


