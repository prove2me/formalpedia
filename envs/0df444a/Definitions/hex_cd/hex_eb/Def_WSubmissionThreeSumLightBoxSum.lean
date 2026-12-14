-- Prove2me | Definitions.hex_cd.hex_eb.Def_WSubmissionThreeSumLightBoxSum
-- name    : WSubmissionThreeSumLightBoxSum
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:41:51.286063+00:00
-- url     : https://prove2.me/theorems/cdeb79d8-4464-50e1-bf79-350824ef99a8
-- title:
--   W module Submission.ThreeSum.LightBoxSum
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_db.hex_0f.Def_WSubmissionThreeSumLightQueryBox
import Definitions.hex_51.hex_b9.Def_WSubmissionThreeSumBoxBounds
import Definitions.hex_e5.hex_c1.Def_WSubmissionThreeSumApspLangLibCopy
import Definitions.hex_8d.hex_b2.Def_WSubmissionThreeSumApspLangLibSeg
import Definitions.hex_f8.hex_c3.Def_WSubmissionThreeSumLightPascal
import Definitions.hex_53.hex_1b.Def_WSubmissionThreeSumLightSubsetAddress
import Definitions.hex_d9.hex_25.Def_WSubmissionThreeSumSubsetAddress
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Summing the canonical boxes of a sparse query

The missing-subset masks are loaded from an actual array, and every
summand is produced by the verified box-query procedure. Signed
accumulator bounds follow from bounds on the original leaf weights.
The final theorem identifies the sum with the canonical powerset-card
sum whenever the mask array is an exact enumeration of that family.
-/

namespace ThreeSum.LightBoxSum

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def boxValue {L : ℕ} (Q : Finset (Fin L)) (weight : Finset (Fin L) → ℤ)
    (U : Finset (Fin L)) : ℤ := SparseBoxes.boxSum (Q \ U) (SparseBoxes.queryFree Q U) weight

def partialSum {L : ℕ} (Q : Finset (Fin L)) (weight : Finset (Fin L) → ℤ)
    (missing : List (Finset (Fin L))) (j : ℕ) : ℤ :=
  ((missing.map (boxValue Q weight)).take j).sum

theorem partialSum_succ {L : ℕ} (Q : Finset (Fin L)) (weight : Finset (Fin L) → ℤ)
    (missing : List (Finset (Fin L))) {j : ℕ} (hj : j < missing.length) :
    partialSum Q weight missing (j+1) = partialSum Q weight missing j+boxValue Q weight missing[j] := by
  unfold partialSum
  rw [List.sum_take_succ _ _ (by simpa using hj),List.getElem_map]

@[simp] theorem partialSum_length {L : ℕ} (Q : Finset (Fin L)) (weight : Finset (Fin L) → ℤ)
    (missing : List (Finset (Fin L))) :
    partialSum Q weight missing missing.length = (missing.map (boxValue Q weight)).sum := by
  unfold partialSum
  have he : missing.length = (missing.map (boxValue Q weight)).length := (List.length_map _).symm
  rw [he,List.take_length]

def roundBody (pBox : ℕ) : Stmt :=
  .call pBox [v 0,v 1,v 2,v 3,v 4,M (v 6 +' v 10),v 7,v 8] 11 ;;
  .set 9 (v 9 +' v 11)

/-- Arguments: width, cutoff, Q cardinality and mask, missing cardinality,
number of masks, mask base, box-table base, polynomial scratch base. -/
def body (pBox : ℕ) : Stmt :=
  .set 9 (k 0) ;;
  .for 10 (v 5) (roundBody pBox) ;;
  .set 0 (v 9)

def time (L n : ℕ) : ℕ := n*(LightQueryBox.time L+60)+40

def Inv {L : ℕ} (μ : ℕ → ℤ) (Q : Finset (Fin L)) (weight : Finset (Fin L) → ℤ)
    (missing : List (Finset (Fin L))) (cut t maskBase base work j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [L,cut,Q.card,subsetMask Q,t,missing.length,maskBase,base,work,
      partialSum Q weight missing j,j,r],μ'⟩ ∧ Kept μ μ' work

theorem meets
    {pMain pBox pMinimum pLookup pSize pAddress pSetup pBuild pFill pRow pLinear pPowers pRank pOffset pErase : ℕ}
    (hmain : P[pMain]? = some (body pBox))
    (hBox : P[pBox]? = some (LightQueryBox.body pMinimum pLookup))
    (hMinimum : P[pMinimum]? = some (LightMaskMinimum.body pPowers pErase))
    (hLookup : P[pLookup]? = some (LightStageLookup.body pSize pAddress))
    (hSize : P[pSize]? = some (LightDownsetSize.body pSetup pOffset))
    (hAddress : P[pAddress]? = some (LightDownsetAddress.body pSetup pOffset))
    (C : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some LightSubsetOffset.body)
    (hErase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {L cut t maskBase base work B d : ℕ}
    (Q : Finset (Fin L)) (missing : List (Finset (Fin L))) (weight : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ work)
    (hmasks : maskBase+missing.length ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (haccWord : ((missing.length*(2^L*B) : ℕ) : ℤ) ≤ lim.word)
    (hvalid : ∀ U ∈ missing, U ⊆ Q ∧ U.card = t ∧ (Q \ U).card ≤ cut)
    (hweight : ∀ S, S.card ≤ cut → |weight S| ≤ B)
    (hstored : LightBoxStages.StoredThrough μ base cut weight L)
    (hseg : SegN μ maskBase (missing.map subsetMask))
    (hd : d+L+7 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,Q.card,subsetMask Q,t,missing.length,maskBase,base,work]
      μ (time L missing.length)
      (fun r μ' => r = (missing.map (boxValue Q weight)).sum ∧ Kept μ μ' work) := by
  have hboxBound : ∀ U ∈ missing, |boxValue Q weight U| ≤ ((2^L*B : ℕ) : ℤ) := by
    intro U hU
    exact BoxBounds.boxSum_abs_le (Q \ U) (SparseBoxes.queryFree Q U) weight
      (hvalid U hU).2.2 hweight
  have hacc (j : ℕ) : |partialSum Q weight missing j| ≤ lim.word := by
    have hh := List.abs_sum_take_map_le missing (boxValue Q weight) hboxBound j
    have hb : (missing.length : ℤ)*((2^L*B : ℕ) : ℤ) ≤ lim.word := by
      simpa only [Nat.cast_mul] using haccWord
    exact hh.trans hb
  have haddr (j : ℕ) (hj : j ≤ L) (S : Finset (Fin L)) (hS : S.card ≤ cut) :
      LightBoxStages.stageBase base (downsetCap L cut) j+subsetRank S < work := by
    have hr := subsetRank_lt hS
    have hm := Nat.mul_le_mul_right (downsetCap L cut) (Nat.succ_le_succ hj)
    unfold LightBoxStages.stageBase
    simp only [Nat.succ_mul,Nat.add_mul,Nat.one_mul] at hm hdata
    omega
  apply Meets.of_body hmain
  unfold body time
  (focus
    (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
    refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (focus
                    try have := Std.space_le (by assumption)
                    try have := Std.const_le (by assumption)
                    simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := missing.length*(LightQueryBox.time L+50)+20)
    (Q := Inv μ Q weight missing cut t maskBase base work missing.length)
    (Inv μ Q weight missing cut t maskBase base work)
    missing.length (LightQueryBox.time L+40) ?start ?round ?done ?bound
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,μ,?_,SameOn.refl⟩
    simp [update_frame_setLocal,partialSum]
    change frame [(L : ℤ),cut,Q.card,subsetMask Q,t,missing.length,maskBase,base,work,0,0] =
      frame ([(L : ℤ),cut,Q.card,subsetMask Q,t,missing.length,maskBase,base,work,0,0] ++ [0])
    exact (frame_append_zeros _ 1).symm
  case round =>
    rintro j _ hj _ ⟨r,μ',rfl,hkept⟩
    let U := missing[j]
    have hU := hvalid U (List.getElem_mem hj)
    have hstored' : LightBoxStages.StoredThrough μ' base cut weight L := by
      intro i hi S hS
      exact (hkept _ (haddr i hi S hS)).trans (hstored i hi S hS)
    have hmask : μ' (maskBase+j) = (subsetMask U : ℤ) := by
      have hr := hseg.getElem (by simpa using hj)
      simp only [List.getElem_map] at hr
      exact (hkept _ (by omega)).trans hr
    have hc := LightQueryBox.meets (d := d+1) hBox hMinimum hLookup hSize hAddress C hOffset hErase
      Q U weight hw hcut hdata hspace hword hU.1 hU.2.2 hstored' (by omega)
    rw [hU.2.1] at hc
    unfold roundBody
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      first | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_ | refine Ends.callToThen (hc) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmask,LightQueryBox.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hmask,LightQueryBox.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hmask,LightQueryBox.time] <;> omega)
      on_goal -1 => (rintro res μ₁ ⟨hres,hnewKept⟩ <;> try with_unfolding_none refine Ends.skip ?_))
    have hnext := abs_le.mp (hacc (j+1))
    have hsum : partialSum Q weight missing j+boxValue Q weight U =
        partialSum Q weight missing (j+1) := (partialSum_succ Q weight missing hj).symm
    have hres' : res = boxValue Q weight U := hres
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen (partialSum Q weight missing (j+1)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hres',hsum,LightQueryBox.time] <;> first | omega | (ring_nf; omega)) | omega | (simp [hres',hsum,LightQueryBox.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, hres',hsum,LightQueryBox.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,res,μ₁,?_,hkept.trans hnewKept⟩
    simp [update_frame_setLocal]
  case done =>
    intro σ _ h
    exact h
  case bound =>
    rintro j _ hj _ ⟨r,μ',rfl,_⟩
    (focus
      try have := Std.space_le (by assumption)
      try have := Std.const_le (by assumption)
      simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨r,μ',rfl,hkept⟩
    have ha := abs_le.mp (hacc missing.length)
    (focus
      (first | (refine Ends.seqSelf ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)) | (refine Ends.skipLast ?_ <;> (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)))
      refine Ends.setToThen ((missing.map (boxValue Q weight)).sum) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partialSum_length] <;> first | omega | (ring_nf; omega)) | omega | (simp [partialSum_length] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (focus
                      try have := Std.space_le (by assumption)
                      try have := Std.const_le (by assumption)
                      simp [Limits.Addr, abs_le, -abs_mul, partialSum_length] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,hkept⟩

def program : Program :=
  [body 1,LightQueryBox.body 2 3,LightMaskMinimum.body 9 12,LightStageLookup.body 4 5,
    LightDownsetSize.body 6 11,LightDownsetAddress.body 6 11,
    LightSubsetSetup.body 7 9 10,buildBody 8 13,fillBody,powTableBody,
    rankBody 10,LightSubsetOffset.body,LightMaskErase.body 12,rowBody 14,LightArray.linearBody]

theorem program_procs : LightSubsetSetup.Procs program 6 7 8 13 14 9 10 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {L cut t maskBase base work B d : ℕ}
    (Q : Finset (Fin L)) (missing : List (Finset (Fin L))) (weight : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ work) (hmasks : maskBase+missing.length ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (haccWord : ((missing.length*(2^L*B) : ℕ) : ℤ) ≤ lim.word)
    (hvalid : ∀ U ∈ missing, U ⊆ Q ∧ U.card = t ∧ (Q \ U).card ≤ cut)
    (hweight : ∀ S, S.card ≤ cut → |weight S| ≤ B)
    (hstored : LightBoxStages.StoredThrough μ base cut weight L)
    (hseg : SegN μ maskBase (missing.map subsetMask))
    (hd : d+L+7 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,Q.card,subsetMask Q,t,missing.length,maskBase,base,work]
      μ (time L missing.length)
      (fun r μ' => r = (missing.map (boxValue Q weight)).sum ∧ Kept μ μ' work) :=
  meets rfl rfl rfl rfl rfl rfl program_procs rfl rfl Q missing weight hw hcut hdata hmasks
    hspace hword haccWord hvalid hweight hstored hseg hd

theorem sum_eq_canonical {L t : ℕ} (Q : Finset (Fin L)) (weight : Finset (Fin L) → ℤ)
    (missing : List (Finset (Fin L))) (hn : missing.Nodup)
    (hmem : ∀ U, U ∈ missing ↔ U ∈ Q.powersetCard t) :
    (missing.map (boxValue Q weight)).sum =
      ∑ U ∈ Q.powersetCard t, SparseBoxes.boxSum (Q \ U) (SparseBoxes.queryFree Q U) weight := by
  have he : missing.toFinset = Q.powersetCard t := by
    ext U
    simpa using hmem U
  rw [← List.sum_toFinset (boxValue Q weight) hn,he]
  rfl

theorem time_bound (L n : ℕ) : time L n ≤ 3600*(L+1)^2*(n+1) := by
  have h := LightQueryBox.time_bound L
  have hp : 1 ≤ (L+1)^2 := Nat.one_le_pow' 2 L
  have hb : LightQueryBox.time L+60 ≤ 3600*(L+1)^2 := by omega
  have hm := Nat.mul_le_mul_left n hb
  unfold time
  nlinarith

end ThreeSum.LightBoxSum
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


