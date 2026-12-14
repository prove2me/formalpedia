-- Prove2me | Definitions.hex_41.hex_3c.Def_WSubmissionThreeSumLightWeightDecode
-- name    : WSubmissionThreeSumLightWeightDecode
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:00:16.383579+00:00
-- url     : https://prove2.me/theorems/413c0b86-9940-52ca-a0d5-16b1936d8206
-- title:
--   W module Submission.ThreeSum.LightWeightDecode
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_00.hex_1c.Def_WSubmissionThreeSumLightWeightRow
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
import Definitions.hex_6f.hex_6c.Def_WSubmissionThreeSumApspLangCalls
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Actual decoding of the unchanged ordered hash-weight enumeration

The five-procedure program constructs its own power table, then decodes
the even and odd coordinates into two contiguous coefficient rows. The
digits are exactly those of `WeightEnumeration.decodedWeight`, which is
already proved equal to the original `allWeights` enumeration in order.
-/

namespace ThreeSum.LightWeightDecode

open Light

def body (pPowers pRow : ℕ) : Stmt :=
  .set 5 (k 2 *' v 0) ;;
  .call pPowers [v 4,v 5 +' k 1,v 1] 6 ;;
  .call pRow [v 5,v 1,v 2,v 4,k 0,k 2,v 3,v 0] 6 ;;
  .call pRow [v 5,v 1,v 2,v 4,k 1,k 2,v 3 +' v 0,v 0] 6

def time (L k : ℕ) : ℕ := powTableTime (2*L+1)+2*LightWeightRow.time L k+120
def word (L p k : ℕ) : ℕ := LightWeightRow.word (2*L) p k 1 2

def Rows (μ : ℕ → ℤ) (dst L p k : ℕ) : Prop :=
  ∀ i < L,
    μ (dst+i) = (WeightEnumeration.digit p (2*L) k (2*i) : ℤ) ∧
    μ (dst+L+i) = (WeightEnumeration.digit p (2*L) k (2*i+1) : ℤ)

structure Procs (P : Program) (pMain : ℕ) where
  pPowers : ℕ
  pRow : ℕ
  pDigit : ℕ
  pDivide : ℕ
  powers : P[pPowers]? = some powTableBody
  row : P[pRow]? = some (LightWeightRow.body pDigit)
  digit : P[pDigit]? = some (LightRadixDigit.body pDivide)
  divide : P[pDivide]? = some LightSmallDivide.body
  main : P[pMain]? = some (body pPowers pRow)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {L p k dst work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth) (hp : 1 ≤ p)
    (hdst : dst+2*L ≤ work) (hspace : work+(2*L+1) ≤ lim.space)
    (hword : (word L p k : ℤ) ≤ lim.word) :
    Meets lim P pMain d [L,p,k,dst,work] μ (time L k)
      (fun _ μ' => Rows μ' dst L p k ∧
        (∀ e ≤ 2*L, μ' (work+e) = ((p^e : ℕ) : ℤ)) ∧
        KeptBut μ μ' work dst (2*L)) := by
  have hbudget (x : ℕ) (hx : x ≤ word L p k) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hpWord := hbudget p (by unfold word LightWeightRow.word; omega)
  have hkWord := hbudget k (by unfold word LightWeightRow.word; omega)
  have hWWord := hbudget (2*L) (by unfold word LightWeightRow.word; omega)
  have hWWordZ : (2 : ℤ)*L ≤ lim.word := by exact_mod_cast hWWord
  have h2Word := hbudget 2 (by unfold word LightWeightRow.word; omega)
  have hpows : ∀ e ≤ 2*L+1, ((p^e : ℕ) : ℤ) ≤ lim.word := by
    intro e he
    have hh := Nat.pow_le_pow_right hp he
    apply hbudget
    unfold word LightWeightRow.word
    omega
  apply Meets.of_body S.main
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (2*L : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightRow.time,LightRadixDigit.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightRow.time,LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightRow.time,LightRadixDigit.time] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (powTable_meets (d := d+1) (μ := μ) (dst := work) (L := 2*L+1) (b := p) S.powers hw hspace hpows _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (powTable_meets (d := d+1) (μ := μ) (dst := work) (L := 2*L+1) (b := p) S.powers hw hspace hpows) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightRow.time,LightRadixDigit.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightRow.time,LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightRow.time,LightRadixDigit.time] <;> omega)
    on_goal -1 => (rintro value₀ μ₁ ⟨hpow,hkeep₀⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hpow₁ : ∀ e ≤ 2*L, μ₁ (work+e) = ((p^e : ℕ) : ℤ) := by
    intro e he
    exact (hpow e (by simp; omega)).trans (getElem_powList _)
  have hword₀ : (LightWeightRow.word (2*L) p k 0 2 : ℤ) ≤ lim.word := by
    have hh : LightWeightRow.word (2*L) p k 0 2 ≤ word L p k := by
      unfold word LightWeightRow.word
      omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hrow₀ := LightWeightRow.meets (d := d+1) (μ := μ₁)
    (W := 2*L) (p := p) (k := k) (powers := work) (start := 0) (stride := 2)
    (dst := dst) (n := L) S.row S.digit S.divide hw (by omega) hp (by omega)
    hspace (Or.inr (by omega)) hword₀ (by intro i hi; omega) hpow₁
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hrow₀ _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hrow₀) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightRow.time,LightRadixDigit.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightRow.time,LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightRow.time,LightRadixDigit.time] <;> omega)
    on_goal -1 => (rintro value₁ μ₂ ⟨hrowValues₀,hkeep₁⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  have hpow₂ : ∀ e ≤ 2*L, μ₂ (work+e) = ((p^e : ℕ) : ℤ) := by
    intro e he
    rw [hkeep₁ _ (Or.inr (by omega))]
    exact hpow₁ e he
  have hrow₁ := LightWeightRow.meets (d := d+1) (μ := μ₂)
    (W := 2*L) (p := p) (k := k) (powers := work) (start := 1) (stride := 2)
    (dst := dst+L) (n := L) S.row S.digit S.divide hw (by omega) hp (by omega)
    hspace (Or.inr (by omega)) hword (by intro i hi; omega) hpow₂
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    first | refine Ends.callToThen (hrow₁ _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hrow₁) ?_ ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightWeightRow.time,LightRadixDigit.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [LightWeightRow.time,LightRadixDigit.time] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => omega
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul, LightWeightRow.time,LightRadixDigit.time] <;> omega)
    on_goal -1 => (rintro value₂ μ₃ ⟨hrowValues₁,hkeep₂⟩ <;> try with_unfolding_none refine Ends.skip ?_))
  change Rows μ₃ dst L p k ∧
    (∀ e ≤ 2*L, μ₃ (work+e) = ((p^e : ℕ) : ℤ)) ∧ KeptBut μ μ₃ work dst (2*L)
  refine ⟨?_,?_,?_⟩
  · intro i hi
    constructor
    · rw [hkeep₂ _ (Or.inl (by omega))]
      simpa only [Nat.zero_add] using hrowValues₀ i hi
    · simpa only [Nat.add_comm 1] using hrowValues₁ i hi
  · intro e he
    rw [hkeep₂ _ (Or.inr (by omega))]
    exact hpow₂ e he
  · intro a ⟨ha,hout⟩
    rw [hkeep₂ _ (by omega),hkeep₁ _ (by omega)]
    exact hkeep₀ a (Or.inl ha)

def program : Program :=
  [body 1 2,powTableBody,LightWeightRow.body 3,LightRadixDigit.body 4,LightSmallDivide.body]

def programProcs : Procs program 0 := ⟨1,2,3,4,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets
    {μ : ℕ → ℤ} {L p k dst work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth) (hp : 1 ≤ p)
    (hdst : dst+2*L ≤ work) (hspace : work+(2*L+1) ≤ lim.space)
    (hword : (word L p k : ℤ) ≤ lim.word) :
    Meets lim program 0 d [L,p,k,dst,work] μ (time L k)
      (fun _ μ' => Rows μ' dst L p k ∧
        (∀ e ≤ 2*L, μ' (work+e) = ((p^e : ℕ) : ℤ)) ∧
        KeptBut μ μ' work dst (2*L)) :=
  programProcs.meets hw hd hp hdst hspace hword

theorem Rows.decodedWeight {μ : ℕ → ℤ} {dst L p k : ℕ}
    (hrows : Rows μ dst L p k) (i : Fin L) :
    μ (dst+i.val) = ((WeightEnumeration.decodedWeight (K := ZMod p) L p k (i,false)).val : ℤ) ∧
    μ (dst+L+i.val) = ((WeightEnumeration.decodedWeight (K := ZMod p) L p k (i,true)).val : ℤ) := by
  simpa only [WeightEnumeration.decodedWeight_val,WeightEnumeration.coordinateIndex,
    Bool.false_eq_true,ite_false,ite_true,Nat.add_zero] using hrows i.val i.isLt

theorem time_bound (L k : ℕ) : time L k ≤ 600*(L+1)*(k+1) := by
  unfold time LightWeightRow.time LightRadixDigit.time powTableTime
  nlinarith

end ThreeSum.LightWeightDecode
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


