-- Prove2me | Definitions.hex_97.hex_c7.Def_ThreeSumFull11fix3a
-- name    : ThreeSumFull11fix3a
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:08:55.168757+00:00
-- url     : https://prove2.me/theorems/97c7a758-3871-5d8c-883f-bd6fcb86dbc5
-- title:
--   ThreeSumFull11fix3a
-- statement:
--   ThreeSumFull11fix3a is a split continuation chunk in the ThreeSum development, following the published chunk 10fix2. Units 0-8 of the burned 11fix2 file (LightExplicitSum through LightMaskUnion), split at the section boundary, with the same statements and proofs.
-- source:
--   Local v4.33.1 port; see handoffs/threesum/11fix3a/chunk_11fix3a.lean (gate run172).

import Definitions.hex_8e.hex_5c.Def_ThreeSumFull10fix2
import Mathlib
import Mathlib.Data.Finset.Max

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightExplicitSum (from Submission/Submission/ThreeSum/LightExplicitSum.lean) -/

/-!
# Complete execution of the explicit leaves of a sparse query

The loop visits only missing-set cardinalities below the threshold. Each
layer is enumerated inside the actual query mask and immediately evaluated.
One reusable mask buffer is sufficient; all source stages are preserved.
-/

namespace ThreeSum.LightExplicitSum

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open QueryCoordinates

variable {lim : Limits} {P : Program}

structure Procs (P : Program) (pEnum pSum : ℕ) where
  pWeights : ℕ
  pPowers : ℕ
  pErase : ℕ
  pCore : ℕ
  pLeaf : ℕ
  pLookup : ℕ
  pSign : ℕ
  pSize : ℕ
  pAddress : ℕ
  pSetup : ℕ
  pBuild : ℕ
  pFill : ℕ
  pRow : ℕ
  pLinear : ℕ
  pRank : ℕ
  pOffset : ℕ
  enumerate : P[pEnum]? = some (LightQueryEnumeration.body pWeights pCore)
  weights : P[pWeights]? = some (LightQueryWeights.body pPowers pErase)
  erase : P[pErase]? = some (LightMaskErase.body pErase)
  core : P[pCore]? = some (LightSubsetEnumeration.body pCore)
  sum : P[pSum]? = some (LightLeafSum.body pLeaf)
  leaf : P[pLeaf]? = some (LightSignedLeaf.body pLookup pSign)
  lookup : P[pLookup]? = some (LightStageLookup.body pSize pAddress)
  sign : P[pSign]? = some LightSign.body
  size : P[pSize]? = some (LightDownsetSize.body pSetup pOffset)
  address : P[pAddress]? = some (LightDownsetAddress.body pSetup pOffset)
  table : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank
  offset : P[pOffset]? = some LightSubsetOffset.body

def roundBody (pEnum pSum : ℕ) : Stmt :=
  (Stmt.seq (
  .call pEnum [v 0,v 8,v 15,v 12,v 13] 16 ) (Stmt.seq (
  .call pSum [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 15,v 16,v 12,v 10,v 11,v 13] 17 ) (
  .set 14 ((Expr.op Op.add (v 14 ) ( v 17)))
)))

/-- Width, source cutoff, suffix stage, two prefixes, query cardinality and
mask, missing threshold, two source bases, reusable mask buffer and scratch. -/
def body (pEnum pSum : ℕ) : Stmt :=
  (Stmt.seq (
  .set 14 (k 0) ) (Stmt.seq (
  .for 15 (v 9) (roundBody pEnum pSum) ) (
  .set 0 (v 14)
)))

def roundTime (W c t : ℕ) : ℕ := 8000*(W+1)^2*(layerOffset c t+1)

def time (W c t : ℕ) : ℕ := t*(roundTime W c t+30)+40

def Inv {W : ℕ} (μ : ℕ → ℤ) (Q preL preR : Finset (Fin W))
    (f g : Finset (Fin W) → ℤ) (stage cut t baseL baseR maskBase work j : ℕ) (σ : State) : Prop :=
  ∃ (count r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
      Q.card,subsetMask Q,t,baseL,baseR,maskBase,work,
      ExplicitLayers.valueSum Q (SignedLeaf.value f g stage preL preR) j,j,count,r],μ'⟩ ∧
      KeptBut μ μ' work maskBase (layerOffset Q.card t)

theorem meets {pMain pEnum pSum : ℕ}
    (hmain : P[pMain]? = some (body pEnum pSum)) (C : Procs P pEnum pSum)
    {μ : ℕ → ℤ} {W cut stage t maskBase baseL baseR work B D d : ℕ}
    (Q preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ maskBase)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ maskBase)
    (hmasks : maskBase+layerOffset Q.card t ≤ work)
    (hspace : work+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (haccWord : (((layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word)
    (ht : t ≤ Q.card+1)
    (hdisjL : Disjoint preL Q) (hdisjR : Disjoint preR Q)
    (hcardL : (preL ∪ Q).card ≤ cut) (hcardR : (preR ∪ Q).card ≤ cut)
    (hf : ∀ T, T.card ≤ cut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ cut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hd : d+W+8 ≤ lim.depth) :
    Meets lim P pMain d
      [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,Q.card,subsetMask Q,
        t,baseL,baseR,maskBase,work] μ (time W Q.card t)
      (fun r μ' => r = ExplicitLayers.valueSum Q (SignedLeaf.value f g stage preL preR) t ∧
        KeptBut μ μ' work maskBase (layerOffset Q.card t)) := by
  have hQcard : Q.card ≤ W := by simpa using Finset.card_le_univ Q
  have henumSpace : work+(2*W+2) ≤ lim.space := by unfold tableSize at hspace; nlinarith
  have henumWord : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : (2^(W+1) : ℕ) ≤ (W+1)*2^(W+1) := Nat.le_mul_of_pos_left _ (by omega)
    exact (by exact_mod_cast hh : ((2^(W+1) : ℕ) : ℤ) ≤ (((W+1)*2^(W+1) : ℕ) : ℤ)).trans hword
  have hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word := by
    have hh := Nat.le_mul_of_pos_left ((2^stage*B)*(2^stage*D)) (by omega : 0 < layerOffset Q.card t+1)
    exact (by exact_mod_cast hh : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤
      (((layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ)).trans haccWord
  have hweight (S : Finset (Fin W)) (hS : S ⊆ Q) :
      |SignedLeaf.value f g stage preL preR S| ≤ (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) :=
    SignedLeaf.abs_value_le f g stage preL preR S hstage
      ((Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl preL) hS)).trans hcardL)
      ((Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl preR) hS)).trans hcardR) hf hg
  have hacc (j : ℕ) (hj : j ≤ t) :
      |ExplicitLayers.valueSum Q (SignedLeaf.value f g stage preL preR) j| ≤ lim.word := by
    have hh := ExplicitLayers.valueSum_abs_le Q (SignedLeaf.value f g stage preL preR) j hweight
    have hn : layerOffset Q.card j*((2^stage*B)*(2^stage*D)) ≤
        (layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) :=
      Nat.mul_le_mul_right _ ((layerOffset_mono Q.card hj).trans (Nat.le_succ _))
    have hz : ((layerOffset Q.card j*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤
        (((layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) := by exact_mod_cast hn
    exact hh.trans (hz.trans haccWord)
  have haddr {base : ℕ} (hdata : base+(W+1)*downsetCap W cut ≤ maskBase)
      (j : ℕ) (hj : j ≤ W) (S : Finset (Fin W)) (hS : S.card ≤ cut) :
      LightZetaStages.stageBase base (downsetCap W cut) j+subsetRank S < maskBase := by
    have hr := subsetRank_lt hS
    have hm := Nat.mul_le_mul_right (downsetCap W cut) (Nat.succ_le_succ hj)
    unfold LightZetaStages.stageBase
    simp only [Nat.succ_mul] at hm hdata
    omega
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := t*(roundTime W Q.card t+20)+20)
    (Q := Inv μ Q preL preR f g stage cut t baseL baseR maskBase work t)
    (Inv μ Q preL preR f g stage cut t baseL baseR maskBase work)
    t (roundTime W Q.card t) ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,0,μ,?_,SameOn.refl⟩
    simp [update_frame_setLocal]
    change frame [(W : ℤ),cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
      Q.card,subsetMask Q,t,baseL,baseR,maskBase,work,0,0] =
      frame ([(W : ℤ),cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
      Q.card,subsetMask Q,t,baseL,baseR,maskBase,work,0,0] ++ [0,0])
    exact (frame_append_zeros _ 2).symm
  case round =>
    rintro j _ hj _ ⟨count,r,μ',rfl,hkeep⟩
    have hcap := ExplicitLayers.choose_le_offset (c := Q.card) hj
    have hEnumTime : LightQueryEnumeration.time W Q.card j ≤
        1400*(W+1)^2*(layerOffset Q.card t+1) :=
      (LightQueryEnumeration.time_bound hQcard).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hcap))
    have hSumTime : LightLeafSum.time W (Q.card.choose j) ≤
        5900*(W+1)^2*(layerOffset Q.card t+1) :=
      (LightLeafSum.time_bound W _).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ hcap))
    have hp : 1 ≤ (W+1)^2*(layerOffset Q.card t+1) := Nat.mul_pos (by positivity) (by omega)
    have hround : LightQueryEnumeration.time W Q.card j+
        LightLeafSum.time W (Q.card.choose j)+100 ≤ roundTime W Q.card t := by
      unfold roundTime
      nlinarith
    have he := LightQueryEnumeration.meets (d := d+1) (μ := μ')
      (t := j) (dst := maskBase) (work := work) C.enumerate C.weights C.table.powers C.erase C.core
      Q hw henumSpace henumWord (by omega) (by omega) (by omega)
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (he _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen he ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro newCount μ₁ ⟨hcount,hmaskSeg,_,hkeepEnum⟩; try with_unfolding_none refine Ends.skip ?_))
    have hkeep₁ : KeptBut μ μ₁ work maskBase (layerOffset Q.card t) := by
      intro i hi
      exact (hkeepEnum i ⟨hi.1,by rcases hi.2 with h | h <;> omega⟩).trans (hkeep i hi)
    have hstoredL₁ : LightZetaStages.StoredThrough μ₁ baseL cut f W := by
      intro i hi S hS
      have ha := haddr hdataL i hi S hS
      exact (hkeep₁ _ ⟨by omega,Or.inl ha⟩).trans (hstoredL i hi S hS)
    have hstoredR₁ : LightZetaStages.StoredThrough μ₁ baseR cut g W := by
      intro i hi S hS
      have ha := haddr hdataR i hi S hS
      exact (hkeep₁ _ ⟨by omega,Or.inl ha⟩).trans (hstoredR i hi S hS)
    have hsumWord : (((missingSets Q j).length*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word := by
      have hn := Nat.mul_le_mul_right ((2^stage*B)*(2^stage*D)) (hcap.trans (Nat.le_succ _))
      have hz : ((Q.card.choose j*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤
        (((layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) := by exact_mod_cast hn
      simpa only [missingSets_length] using hz.trans haccWord
    have hs := LightLeafSum.meets (d := d+1) (μ := μ₁) C.sum C.leaf C.lookup C.sign C.size C.address C.table C.offset
      Q preL preR (missingSets Q j) f g hw hcut hstage (by omega) (by omega)
      (by simpa using (show maskBase+Q.card.choose j ≤ work by omega)) hspace hword hproductWord hsumWord
      hdisjL hdisjR hcardL hcardR hf hg
      (fun U hU => (missingSets_mem Q U j).mp hU) hstoredL₁ hstoredR₁ hmaskSeg (by omega)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcount, missingSets_length, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcount, missingSets_length] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcount, missingSets_length] <;> omega)
      on_goal -1 => (rintro res μ₂ ⟨hres,hkeepSum⟩; try with_unfolding_none refine Ends.skip ?_))
    have hnext := abs_le.mp (hacc (j+1) (by omega))
    have hres' : res = ((missingSets Q j).map fun U => SignedLeaf.value f g stage preL preR (Q \ U)).sum := hres
    have hsucc := ExplicitLayers.valueSum_succ Q (SignedLeaf.value f g stage preL preR) j
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (ExplicitLayers.valueSum Q (SignedLeaf.value f g stage preL preR) (j+1)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hres', hsucc, ]; first | omega | (ring_nf; omega)) | omega | (simp [hres', hsucc] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hres', hsucc] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,newCount,res,μ₂,?_,?_⟩
    · simp [update_frame_setLocal]
    · intro i hi
      exact (hkeepSum i hi.1).trans (hkeep₁ i hi)
  case done =>
    intro σ _ h
    exact h
  case bound =>
    rintro j _ hj _ ⟨count,r,μ',rfl,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨count,r,μ',rfl,hkeep⟩
    have ha := abs_le.mp (hacc t le_rfl)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (ExplicitLayers.valueSum Q (SignedLeaf.value f g stage preL preR) t) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,hkeep⟩

def program : Program :=
  [body 1 4,LightQueryEnumeration.body 2 3,LightQueryWeights.body 14 17,
    LightSubsetEnumeration.body 3,LightLeafSum.body 5,LightSignedLeaf.body 6 18,
    LightStageLookup.body 7 8,LightDownsetSize.body 9 16,LightDownsetAddress.body 9 16,
    LightSubsetSetup.body 10 14 15,buildBody 11 12,fillBody,rowBody 13,LightArray.linearBody,
    powTableBody,rankBody 15,LightSubsetOffset.body,LightMaskErase.body 17,LightSign.body]

def program_procs : Procs program 1 4 where
  pWeights := 2
  pPowers := 14
  pErase := 17
  pCore := 3
  pLeaf := 5
  pLookup := 6
  pSign := 18
  pSize := 7
  pAddress := 8
  pSetup := 9
  pBuild := 10
  pFill := 11
  pRow := 12
  pLinear := 13
  pRank := 15
  pOffset := 16
  enumerate := rfl
  weights := rfl
  erase := rfl
  core := rfl
  sum := rfl
  leaf := rfl
  lookup := rfl
  sign := rfl
  size := rfl
  address := rfl
  table := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  offset := rfl

theorem program_meets    {μ : ℕ → ℤ} {W cut stage t maskBase baseL baseR work B D d : ℕ}
    (Q preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ maskBase)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ maskBase)
    (hmasks : maskBase+layerOffset Q.card t ≤ work)
    (hspace : work+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (haccWord : (((layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word)
    (ht : t ≤ Q.card+1)
    (hdisjL : Disjoint preL Q) (hdisjR : Disjoint preR Q)
    (hcardL : (preL ∪ Q).card ≤ cut) (hcardR : (preR ∪ Q).card ≤ cut)
    (hf : ∀ T, T.card ≤ cut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ cut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hd : d+W+8 ≤ lim.depth) :
    Meets lim program 0 d
      [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,Q.card,subsetMask Q,
        t,baseL,baseR,maskBase,work] μ (time W Q.card t)
      (fun r μ' => r = ExplicitLayers.valueSum Q (SignedLeaf.value f g stage preL preR) t ∧
        KeptBut μ μ' work maskBase (layerOffset Q.card t)) :=
  meets rfl program_procs Q preL preR f g hw hcut hstage hdataL hdataR hmasks hspace hword
    haccWord ht hdisjL hdisjR hcardL hcardR hf hg hstoredL hstoredR hd

theorem time_bound {W c t : ℕ} (ht : t ≤ W+1) :
    time W c t ≤ 8200*(W+1)^3*(layerOffset c t+1) := by
  have hp : 1 ≤ (W+1)^2*(layerOffset c t+1) := Nat.mul_pos (by positivity) (by omega)
  have hm := Nat.mul_le_mul_right (roundTime W c t+30) ht
  unfold time roundTime at *
  nlinarith

end ThreeSum.LightExplicitSum
end

section
/-! unit: Submission.ThreeSum.LightMaskMinimum (from Submission/Submission/ThreeSum/LightMaskMinimum.lean) -/

/-!
# Computing the least coordinate of a nonempty mask

The program constructs its own powers table, scans the bit positions,
and uses the verified mask-deletion test. Its work is quadratic in the
width and its scratch is linear. It never scans mask values.
-/

namespace ThreeSum.LightMaskMinimum

open Light ThreeSum.SubsetAddress ThreeSum.MaskErase ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def best {L : ℕ} (S : Finset (Fin L)) (hS : S.Nonempty) (j : ℕ) : ℕ :=
  if (S.min' hS).val < j then (S.min' hS).val else L

def roundBody (pErase : ℕ) : Stmt :=
  (Stmt.seq (
  .call pErase [v 0,v 5,v 1,v 0,v 2] 6 ) (
  .ite ((Cond.lt (v 6 ) ( v 1))) (.ite ((Cond.lt (v 5 ) ( v 4))) (.set 4 (v 5)) .skip) .skip
))

/-- Arguments: width, nonempty mask, scratch base. -/
def body (pPowers pErase : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPowers [v 2,(Expr.op Op.add (v 0 ) ( k 1)),k 2] 3 ) (Stmt.seq (
  .set 4 (v 0) ) (Stmt.seq (
  .for 5 (v 0) (roundBody pErase) ) (
  .set 0 (v 4)
))))

def time (L : ℕ) : ℕ := powTableTime (L+1)+L*(LightMaskErase.time L+100)+100

def Inv {L : ℕ} (μ : ℕ → ℤ) (S : Finset (Fin L)) (hS : S.Nonempty)
    (work : ℕ) (powRet : ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ r : ℤ, σ = ⟨frame [L,subsetMask S,work,powRet,best S hS j,j,r],μ⟩

theorem meets {pMain pPowers pErase : ℕ}
    (hmain : P[pMain]? = some (body pPowers pErase))
    (hPowers : P[pPowers]? = some powTableBody)
    (hErase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {L work d : ℕ} (S : Finset (Fin L)) (hS : S.Nonempty)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hd : d+L+1 ≤ lim.depth) :
    Meets lim P pMain d [L,subsetMask S,work] μ (time L)
      (fun r μ' => r = ((S.min' hS).val : ℤ) ∧ Kept μ μ' work) := by
  have hmin : (S.min' hS).val < L := (S.min' hS).isLt
  have hbase : (2 : ℤ) ≤ lim.word := by
    have hh : (2^1 : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by exact_mod_cast hh : (2 : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ)).trans hword
  apply Meets.of_body hmain
  unfold body time
  have hp := powTable_meets (d := d+1) (μ := μ) (dst := work)
    (L := L+1) (b := 2) hPowers hw hspace (by
      intro i hi
      have hh : (2^i : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) hi
      exact (by exact_mod_cast hh : ((2^i : ℕ) : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ)).trans hword)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hp ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro powRet μ₁ ⟨hpow,hkept⟩; try with_unfolding_none refine Ends.skip ?_))
  have hpowers := powers_of_segment hpow
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := L*(LightMaskErase.time L+80)+20)
    (Q := Inv μ₁ S hS work powRet L)
    (Inv μ₁ S hS work powRet) L (LightMaskErase.time L+60)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,?_⟩
    simp [Inv,best,update_frame_setLocal]
    change frame [(L : ℤ),subsetMask S,work,powRet,L,0] =
      frame ([(L : ℤ),subsetMask S,work,powRet,L,0] ++ [0])
    exact (frame_append_zeros _ 1).symm
  case round =>
    rintro j _ hj _ ⟨r,rfl⟩
    have hb : best S hS j ≤ L := by unfold best; split <;> omega
    have hc := LightMaskErase.meets hErase μ₁ hw hspace hword hpowers
      L j (subsetMask S) le_rfl (Nat.le_of_lt hj) (subsetMask_isMask S).1
      (d+1) (by omega)
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro erased μ₂ ⟨herased,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((eraseMask L j (subsetMask S) : ℤ) < (subsetMask S : ℤ)) (fun hbit => ?_) (fun hnbit => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, herased, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [herased, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, herased, LightMaskErase.time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have ha : (⟨j,hj⟩ : Fin L) ∈ S :=
        (eraseMask_lt_iff S ⟨j,hj⟩).mp (by exact_mod_cast hbit)
      have hminle : (S.min' hS).val ≤ j := Finset.min'_le S ⟨j,hj⟩ ha
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((j : ℤ) < (best S hS j : ℤ)) (fun hless => ?_) (fun hnless => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      · have hbestgt : j < best S hS j := by exact_mod_cast hless
        have heq : (S.min' hS).val = j := by
          unfold best at hbestgt
          split at hbestgt <;> omega
        have hnext : best S hS (j+1) = j := by simp [best,heq]
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (j : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        refine ⟨by simp,erased,?_⟩
        simp [Inv,update_frame_setLocal,hnext]
      · have hbestle : best S hS j ≤ j := by
          have hh : ¬j < best S hS j := by exact_mod_cast hnless
          omega
        have hlt : (S.min' hS).val < j := by
          unfold best at hbestle
          split at hbestle <;> omega
        have heq : best S hS j = best S hS (j+1) := by
          simp [best,hlt,show (S.min' hS).val < j+1 by omega]
        apply Ends.skip
        refine ⟨by simp,erased,?_⟩
        simp [Inv,update_frame_setLocal,heq]
    · have ha : (⟨j,hj⟩ : Fin L) ∉ S := by
        intro hh
        exact hnbit (by exact_mod_cast (eraseMask_lt_iff S ⟨j,hj⟩).mpr hh)
      have hne : (S.min' hS).val ≠ j := by
        intro hh
        have he : S.min' hS = (⟨j,hj⟩ : Fin L) := Fin.ext hh
        exact ha (he ▸ Finset.min'_mem S hS)
      have heq : best S hS j = best S hS (j+1) := by
        unfold best
        have hh : (S.min' hS).val < j ↔ (S.min' hS).val < j+1 := by omega
        simp only [hh]
      apply Ends.skip
      refine ⟨by simp,erased,?_⟩
      simp [Inv,update_frame_setLocal,heq]
  case done =>
    intro σ _ h
    exact h
  case bound =>
    rintro j _ hj _ ⟨r,rfl⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨r,rfl⟩
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((S.min' hS).val : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, best, hmin, ]; first | omega | (ring_nf; omega)) | omega | (simp [best, hmin] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, best, hmin] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,fun i hi => hkept i (Or.inl hi)⟩

def program : Program := [body 1 2,powTableBody,LightMaskErase.body 2]

theorem program_meets {μ : ℕ → ℤ} {L work d : ℕ}
    (S : Finset (Fin L)) (hS : S.Nonempty)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hd : d+L+1 ≤ lim.depth) :
    Meets lim program 0 d [L,subsetMask S,work] μ (time L)
      (fun r μ' => r = ((S.min' hS).val : ℤ) ∧ Kept μ μ' work) :=
  meets rfl rfl rfl S hS hw hspace hword hd

theorem time_bound (L : ℕ) : time L ≤ 500*(L+1)^2 := by
  unfold time powTableTime LightMaskErase.time
  nlinarith

end ThreeSum.LightMaskMinimum
end

section
/-! unit: Submission.ThreeSum.LightQueryBox (from Submission/Submission/ThreeSum/LightQueryBox.lean) -/

/-!
# Executing a canonical sparse-query box

Given valid masks `U ⊆ Q`, the program subtracts their masks and
cardinalities, computes the least missing coordinate itself, computes
the compact stage address, and reads the signed box sum. The empty
missing set uses the final prefix stage. No address or minimum is
provided as advice.
-/

namespace ThreeSum.LightQueryBox

open Light ThreeSum.SubsetAddress ThreeSum.MaskDifference
open ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

/-- Arguments: width, cutoff, Q cardinality and mask, U cardinality and
mask, box-table base, polynomial scratch base. -/
def body (pMinimum pLookup : ℕ) : Stmt :=
  (Stmt.seq (
  .set 8 ((Expr.op Op.sub (v 2 ) ( v 4))) ) (Stmt.seq (
  .set 9 ((Expr.op Op.sub (v 3 ) ( v 5))) ) (Stmt.seq (
  .ite ((Cond.eq (v 5 ) ( k 0))) (.set 10 (v 0))
    (.call pMinimum [v 0,v 5,v 7] 10) ) (
  .call pLookup [v 0,v 1,v 8,v 9,v 10,v 6,v 7] 0
))))

def time (L : ℕ) : ℕ := LightMaskMinimum.time L+LightStageLookup.time L+120

theorem meets
    {pMain pMinimum pLookup pSize pAddress pSetup pBuild pFill pRow pLinear pPowers pRank pOffset pErase : ℕ}
    (hmain : P[pMain]? = some (body pMinimum pLookup))
    (hMinimum : P[pMinimum]? = some (LightMaskMinimum.body pPowers pErase))
    (hLookup : P[pLookup]? = some (LightStageLookup.body pSize pAddress))
    (hSize : P[pSize]? = some (LightDownsetSize.body pSetup pOffset))
    (hAddress : P[pAddress]? = some (LightDownsetAddress.body pSetup pOffset))
    (C : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some LightSubsetOffset.body)
    (hErase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {L cut base work d : ℕ}
    (Q U : Finset (Fin L)) (weight : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hU : U ⊆ Q) (hflags : (Q \ U).card ≤ cut)
    (hstored : LightBoxStages.StoredThrough μ base cut weight L)
    (hd : d+L+6 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,Q.card,subsetMask Q,U.card,subsetMask U,base,work] μ (time L)
      (fun r μ' => r = SparseBoxes.boxSum (Q \ U) (SparseBoxes.queryFree Q U) weight ∧
        Kept μ μ' work) := by
  have hword₀ : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : (2^(L+1) : ℕ) ≤ (L+1)*2^(L+1) := Nat.le_mul_of_pos_left _ (by omega)
    exact (by exact_mod_cast hh : ((2^(L+1) : ℕ) : ℤ) ≤
      (((L+1)*2^(L+1) : ℕ) : ℤ)).trans hword
  have hpow : (2^L : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpowZ : ((2^L : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast hpow : ((2^L : ℕ) : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ)).trans hword₀
  have hcardle := Finset.card_le_card hU
  have hcardDiff := Finset.card_sdiff_of_subset hU
  have hcard : (Q.card : ℤ)-(U.card : ℤ) = ((Q \ U).card : ℤ) := by omega
  have hmask := subsetMask_sdiff_int Q U hU
  have hmaskBound : (subsetMask (Q \ U) : ℤ) < ((2^L : ℕ) : ℤ) := by
    exact_mod_cast (subsetMask_isMask (Q \ U)).1
  have hmaskNonneg : (0 : ℤ) ≤ subsetMask (Q \ U) := Int.natCast_nonneg _
  have hr := subsetRank_lt hflags
  have haddr (j : ℕ) (hj : j ≤ L) : LightStageLookup.readAddr cut base j (Q \ U) < work := by
    have hm := Nat.mul_le_mul_right (downsetCap L cut) (Nat.succ_le_succ hj)
    unfold LightStageLookup.readAddr
    simp only [Nat.succ_mul,Nat.add_mul,Nat.one_mul] at hm hdata
    omega
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((Q \ U).card : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcard, LightMaskMinimum.time, LightStageLookup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcard, LightMaskMinimum.time, LightStageLookup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcard, LightMaskMinimum.time, LightStageLookup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask (Q \ U) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmask, LightMaskMinimum.time, LightStageLookup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmask, LightMaskMinimum.time, LightStageLookup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmask, LightMaskMinimum.time, LightStageLookup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.iteLast
    (T := LightMaskMinimum.time L+20)
    (Q := fun σ => ∃ (j : ℕ), j ≤ L ∧
      σ.loc = frame (setLocal (setLocal (setLocal
        [L,cut,Q.card,subsetMask Q,U.card,subsetMask U,base,work]
        8 ((Q \ U).card : ℤ)) 9 (subsetMask (Q \ U) : ℤ)) 10 (j : ℤ)) ∧
      Kept μ σ.mem work ∧
      σ.mem (LightStageLookup.readAddr cut base j (Q \ U)) =
        SparseBoxes.boxSum (Q \ U) (SparseBoxes.queryFree Q U) weight)
    ?zero ?nonzero (by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskMinimum.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskMinimum.time] <;> first | omega | (ring_nf; omega)))))
    ?after (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskMinimum.time, LightStageLookup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskMinimum.time, LightStageLookup.time] <;> first | omega | (ring_nf; omega))))
  case zero =>
    intro hz
    have hz' : subsetMask U = 0 := by exact_mod_cast (by simpa using hz : (subsetMask U : ℤ) = 0)
    have hUempty := (subsetMask_eq_zero_iff U).mp hz'
    have hread : μ (LightStageLookup.readAddr cut base L (Q \ U)) =
        SparseBoxes.boxSum (Q \ U) (SparseBoxes.queryFree Q U) weight := by
      have hh := LightBoxStages.stored_box_lookup hstored le_rfl (Q \ U) hflags
      simpa [LightStageLookup.readAddr,LightBoxStages.stageBase,SparseBoxes.queryFree,hUempty] using hh
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskMinimum.time, LightStageLookup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskMinimum.time, LightStageLookup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskMinimum.time, LightStageLookup.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨L,le_rfl,rfl,SameOn.refl,hread⟩
  case nonzero =>
    intro hz
    have hUpos : U.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro he
      apply hz
      simp [he,subsetMask_empty]
    have hm := LightMaskMinimum.meets (d := d+1) (μ := μ) (work := work)
      hMinimum C.powers hErase U hUpos
      hw (by omega) hword₀ (by omega)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hm _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hm ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskMinimum.time, LightStageLookup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskMinimum.time, LightStageLookup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskMinimum.time, LightStageLookup.time] <;> omega)
      on_goal -1 => (rintro smallest μ₁ ⟨hsmallest,hminKept⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨(U.min' hUpos).val,Nat.le_of_lt (U.min' hUpos).isLt,?_,hminKept,?_⟩
    · simp only [hsmallest]
    · have hh := LightBoxStages.stored_query_box hstored Q U hUpos hflags
      exact (hminKept _ (haddr _ (Nat.le_of_lt (U.min' hUpos).isLt))).trans hh
  case after =>
    rintro σ ⟨j,hj,hloc,hkept,hread⟩
    rcases σ with ⟨loc,μ'⟩
    simp only at hloc hkept hread
    subst loc
    have hc := LightStageLookup.meets (d := d+1) hLookup hSize hAddress C hOffset
      (Q \ U) (SparseBoxes.boxSum (Q \ U) (SparseBoxes.queryFree Q U) weight)
      hw hcut hdata hspace hword hflags hj hread (by omega)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskMinimum.time, LightStageLookup.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskMinimum.time, LightStageLookup.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskMinimum.time, LightStageLookup.time] <;> omega)
      on_goal -1 => (rintro res μ₁ ⟨hres,hnewKept⟩; try with_unfolding_none refine Ends.skip ?_))
    exact ⟨hres,hkept.trans hnewKept⟩

def program : Program :=
  [body 1 2,LightMaskMinimum.body 8 11,LightStageLookup.body 3 4,
    LightDownsetSize.body 5 10,LightDownsetAddress.body 5 10,
    LightSubsetSetup.body 6 8 9,buildBody 7 12,fillBody,powTableBody,
    rankBody 9,LightSubsetOffset.body,LightMaskErase.body 11,rowBody 13,LightArray.linearBody]

theorem program_procs : LightSubsetSetup.Procs program 5 6 7 12 13 8 9 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {L cut base work d : ℕ}
    (Q U : Finset (Fin L)) (weight : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hU : U ⊆ Q) (hflags : (Q \ U).card ≤ cut)
    (hstored : LightBoxStages.StoredThrough μ base cut weight L)
    (hd : d+L+6 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,Q.card,subsetMask Q,U.card,subsetMask U,base,work] μ (time L)
      (fun r μ' => r = SparseBoxes.boxSum (Q \ U) (SparseBoxes.queryFree Q U) weight ∧
        Kept μ μ' work) :=
  meets rfl rfl rfl rfl rfl program_procs rfl rfl Q U weight hw hcut hdata hspace hword
    hU hflags hstored hd

theorem time_bound (L : ℕ) : time L ≤ 3500*(L+1)^2 := by
  have hm := LightMaskMinimum.time_bound L
  have hl := LightStageLookup.time_bound L
  have hp : 1 ≤ (L+1)^2 := Nat.one_le_pow' 2 L
  unfold time
  omega

end ThreeSum.LightQueryBox
end

section
/-! unit: Submission.ThreeSum.BoxBounds (from Submission/Submission/ThreeSum/BoxBounds.lean) -/

/-! # Derived integer bounds for signed sparse-box sums -/

namespace ThreeSum.BoxBounds

open Finset ThreeSum.SubsetAddress

theorem boxSum_abs_le {L cut U : ℕ} (flags free : Finset (Fin L))
    (weight : Finset (Fin L) → ℤ) (hflags : flags.card ≤ cut)
    (hweight : ∀ S, S.card ≤ cut → |weight S| ≤ U) :
    |SparseBoxes.boxSum flags free weight| ≤ ((2^L*U : ℕ) : ℤ) := by
  have hwidth := (subsetMask_isMask flags).le_width
  have hpow := Nat.pow_le_pow_right (show 1 ≤ (2 : ℕ) by decide) hwidth
  have hmul := Nat.mul_le_mul_right U hpow
  unfold SparseBoxes.boxSum
  calc
    _ ≤ ∑ leaf ∈ flags.powerset, |if flags \ free ⊆ leaf then weight leaf else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _leaf ∈ flags.powerset, (U : ℤ) := by
      apply Finset.sum_le_sum
      intro leaf hl
      have hcard := (Finset.card_le_card (Finset.mem_powerset.mp hl)).trans hflags
      split
      · exact hweight leaf hcard
      · simp
    _ = ((2^flags.card*U : ℕ) : ℤ) := by simp
    _ ≤ _ := by exact_mod_cast hmul

end ThreeSum.BoxBounds
end

section
/-! unit: Submission.ThreeSum.LightBoxSum (from Submission/Submission/ThreeSum/LightBoxSum.lean) -/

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
  (Stmt.seq (
  .call pBox [v 0,v 1,v 2,v 3,v 4,M ((Expr.op Op.add (v 6 ) ( v 10))),v 7,v 8] 11 ) (
  .set 9 ((Expr.op Op.add (v 9 ) ( v 11)))
))

/-- Arguments: width, cutoff, Q cardinality and mask, missing cardinality,
number of masks, mask base, box-table base, polynomial scratch base. -/
def body (pBox : ℕ) : Stmt :=
  (Stmt.seq (
  .set 9 (k 0) ) (Stmt.seq (
  .for 10 (v 5) (roundBody pBox) ) (
  .set 0 (v 9)
)))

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
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := missing.length*(LightQueryBox.time L+50)+20)
    (Q := Inv μ Q weight missing cut t maskBase base work missing.length)
    (Inv μ Q weight missing cut t maskBase base work)
    missing.length (LightQueryBox.time L+40) ?start ?round ?done ?bound
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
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
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmask, LightQueryBox.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmask, LightQueryBox.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmask, LightQueryBox.time] <;> omega)
      on_goal -1 => (rintro res μ₁ ⟨hres,hnewKept⟩; try with_unfolding_none refine Ends.skip ?_))
    have hnext := abs_le.mp (hacc (j+1))
    have hsum : partialSum Q weight missing j+boxValue Q weight U =
        partialSum Q weight missing (j+1) := (partialSum_succ Q weight missing hj).symm
    have hres' : res = boxValue Q weight U := hres
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (partialSum Q weight missing (j+1)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hres', hsum, LightQueryBox.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hres', hsum, LightQueryBox.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hres', hsum, LightQueryBox.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,res,μ₁,?_,hkept.trans hnewKept⟩
    simp [update_frame_setLocal]
  case done =>
    intro σ _ h
    exact h
  case bound =>
    rintro j _ hj _ ⟨r,μ',rfl,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨r,μ',rfl,hkept⟩
    have ha := abs_le.mp (hacc missing.length)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((missing.map (boxValue Q weight)).sum) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, partialSum_length, ]; first | omega | (ring_nf; omega)) | omega | (simp [partialSum_length] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, partialSum_length] <;> omega)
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
end

section
/-! unit: Submission.ThreeSum.LightCanonicalBoxSum (from Submission/Submission/ThreeSum/LightCanonicalBoxSum.lean) -/

/-!
# Complete execution of the canonical box part of a sparse query

The query builds its own missing-subset array inside the actual query mask,
then evaluates every canonical box. Enumeration completeness and uniqueness
are discharged by the verified query-coordinate construction.
-/

namespace ThreeSum.LightCanonicalBoxSum

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open QueryCoordinates

variable {lim : Limits} {P : Program}

/-- Procedure layout shared by complete sparse queries. -/
structure Procs (P : Program) (pEnum pSum : ℕ) where
  pWeights : ℕ
  pPowers : ℕ
  pErase : ℕ
  pCore : ℕ
  pBox : ℕ
  pMinimum : ℕ
  pLookup : ℕ
  pSize : ℕ
  pAddress : ℕ
  pSetup : ℕ
  pBuild : ℕ
  pFill : ℕ
  pRow : ℕ
  pLinear : ℕ
  pRank : ℕ
  pOffset : ℕ
  enumerate : P[pEnum]? = some (LightQueryEnumeration.body pWeights pCore)
  weights : P[pWeights]? = some (LightQueryWeights.body pPowers pErase)
  erase : P[pErase]? = some (LightMaskErase.body pErase)
  core : P[pCore]? = some (LightSubsetEnumeration.body pCore)
  sum : P[pSum]? = some (LightBoxSum.body pBox)
  box : P[pBox]? = some (LightQueryBox.body pMinimum pLookup)
  minimum : P[pMinimum]? = some (LightMaskMinimum.body pPowers pErase)
  lookup : P[pLookup]? = some (LightStageLookup.body pSize pAddress)
  size : P[pSize]? = some (LightDownsetSize.body pSetup pOffset)
  address : P[pAddress]? = some (LightDownsetAddress.body pSetup pOffset)
  table : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank
  offset : P[pOffset]? = some LightSubsetOffset.body

/-- Width, cutoff, query cardinality and mask, missing cardinality,
box-table base, output-mask buffer, polynomial scratch. -/
def body (pEnum pSum : ℕ) : Stmt :=
  (Stmt.seq (
  .call pEnum [v 0,v 3,v 4,v 6,v 7] 8 ) (
  .call pSum [v 0,v 1,v 2,v 3,v 4,v 8,v 6,v 5,v 7] 0
))

def time (W c t : ℕ) : ℕ :=
  LightQueryEnumeration.time W c t+LightBoxSum.time W (c.choose t)+50

theorem meets {pMain pEnum pSum : ℕ}
    (hmain : P[pMain]? = some (body pEnum pSum))
    (C : Procs P pEnum pSum)
    {μ : ℕ → ℤ} {W cut t base maskBase work B d : ℕ}
    (Q : Finset (Fin W)) (weight : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W)
    (hdata : base+(W+1)*downsetCap W cut ≤ maskBase)
    (hmasks : maskBase+Q.card.choose t ≤ work)
    (hspace : work+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (haccWord : ((Q.card.choose t*(2^W*B) : ℕ) : ℤ) ≤ lim.word)
    (ht : t ≤ Q.card+1) (hflags : Q.card-t ≤ cut)
    (hweight : ∀ S, S.card ≤ cut → |weight S| ≤ B)
    (hstored : LightBoxStages.StoredThrough μ base cut weight W)
    (hd : d+W+8 ≤ lim.depth) :
    Meets lim P pMain d [W,cut,Q.card,subsetMask Q,t,base,maskBase,work] μ (time W Q.card t)
      (fun r μ' =>
        r = ∑ U ∈ Q.powersetCard t, SparseBoxes.boxSum (Q \ U) (SparseBoxes.queryFree Q U) weight ∧
        KeptBut μ μ' work maskBase (Q.card.choose t)) := by
  have henumSpace : work+(2*W+2) ≤ lim.space := by
    unfold tableSize at hspace
    nlinarith
  have henumWord : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word := by
    have hm : (2^(W+1) : ℕ) ≤ (W+1)*2^(W+1) := Nat.le_mul_of_pos_left _ (by omega)
    exact (by exact_mod_cast hm : ((2^(W+1) : ℕ) : ℤ) ≤ (((W+1)*2^(W+1) : ℕ) : ℤ)).trans hword
  apply Meets.of_body hmain
  unfold body time
  have he := LightQueryEnumeration.meets (d := d+1) (μ := μ) C.enumerate C.weights C.table.powers C.erase C.core
    Q hw henumSpace henumWord ht hmasks (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (he _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen he ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightQueryEnumeration.time, LightBoxSum.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightQueryEnumeration.time, LightBoxSum.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightQueryEnumeration.time, LightBoxSum.time] <;> omega)
      on_goal -1 => (rintro count μ₁ ⟨hcount,hmaskSeg,_,hkeepEnum⟩; try with_unfolding_none refine Ends.skip ?_))
  have hstored₁ : LightBoxStages.StoredThrough μ₁ base cut weight W := by
    intro j hj S hS
    have hr := subsetRank_lt hS
    have hm := Nat.mul_le_mul_right (downsetCap W cut) (Nat.succ_le_succ hj)
    have ha : LightBoxStages.stageBase base (downsetCap W cut) j+subsetRank S < maskBase := by
      unfold LightBoxStages.stageBase
      simp only [Nat.succ_mul,Nat.add_mul,Nat.one_mul] at hm hdata
      omega
    exact (hkeepEnum _ ⟨by omega,Or.inl ha⟩).trans (hstored j hj S hS)
  have hvalid : ∀ U ∈ missingSets Q t, U ⊆ Q ∧ U.card = t ∧ (Q \ U).card ≤ cut := by
    intro U hU
    have hu := (missingSets_mem Q U t).mp hU
    refine ⟨hu.1,hu.2,?_⟩
    rw [Finset.card_sdiff_of_subset hu.1,hu.2]
    exact hflags
  have hs := LightBoxSum.meets (d := d+1) (μ := μ₁) C.sum C.box C.minimum C.lookup C.size C.address
    C.table C.offset C.erase Q (missingSets Q t) weight hw hcut (by omega)
    (by simpa using hmasks) hspace hword (by simpa using haccWord)
    hvalid hweight hstored₁ hmaskSeg (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightQueryEnumeration.time, LightBoxSum.time, hcount, missingSets_length, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightQueryEnumeration.time, LightBoxSum.time, hcount, missingSets_length] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightQueryEnumeration.time, LightBoxSum.time, hcount, missingSets_length] <;> omega)
      on_goal -1 => (rintro res μ₂ ⟨hres,hkeepSum⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,?_⟩
  · exact hres.trans (LightBoxSum.sum_eq_canonical Q weight (missingSets Q t)
      (missingSets_nodup Q t) (fun U => by simp only [missingSets_mem,Finset.mem_powersetCard]))
  · intro i hi
    exact (hkeepSum i hi.1).trans (hkeepEnum i hi)

def program : Program :=
  [body 1 3,LightQueryEnumeration.body 2 4,LightQueryWeights.body 10 13,
    LightBoxSum.body 5,LightSubsetEnumeration.body 4,LightQueryBox.body 6 7,
    LightMaskMinimum.body 10 13,LightStageLookup.body 8 9,
    LightDownsetSize.body 11 15,LightDownsetAddress.body 11 15,powTableBody,
    LightSubsetSetup.body 12 10 14,buildBody 16 17,LightMaskErase.body 13,
    rankBody 14,LightSubsetOffset.body,fillBody,rowBody 18,LightArray.linearBody]

def program_procs : Procs program 1 3 where
  pWeights := 2
  pPowers := 10
  pErase := 13
  pCore := 4
  pBox := 5
  pMinimum := 6
  pLookup := 7
  pSize := 8
  pAddress := 9
  pSetup := 11
  pBuild := 12
  pFill := 16
  pRow := 17
  pLinear := 18
  pRank := 14
  pOffset := 15
  enumerate := rfl
  weights := rfl
  erase := rfl
  core := rfl
  sum := rfl
  box := rfl
  minimum := rfl
  lookup := rfl
  size := rfl
  address := rfl
  table := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  offset := rfl

theorem program_meets {μ : ℕ → ℤ} {W cut t base maskBase work B d : ℕ}
    (Q : Finset (Fin W)) (weight : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W)
    (hdata : base+(W+1)*downsetCap W cut ≤ maskBase)
    (hmasks : maskBase+Q.card.choose t ≤ work)
    (hspace : work+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (haccWord : ((Q.card.choose t*(2^W*B) : ℕ) : ℤ) ≤ lim.word)
    (ht : t ≤ Q.card+1) (hflags : Q.card-t ≤ cut)
    (hweight : ∀ S, S.card ≤ cut → |weight S| ≤ B)
    (hstored : LightBoxStages.StoredThrough μ base cut weight W)
    (hd : d+W+8 ≤ lim.depth) :
    Meets lim program 0 d [W,cut,Q.card,subsetMask Q,t,base,maskBase,work] μ (time W Q.card t)
      (fun r μ' =>
        r = ∑ U ∈ Q.powersetCard t, SparseBoxes.boxSum (Q \ U) (SparseBoxes.queryFree Q U) weight ∧
        KeptBut μ μ' work maskBase (Q.card.choose t)) :=
  meets rfl program_procs Q weight hw hcut hdata hmasks hspace hword haccWord ht hflags hweight hstored hd

theorem time_bound {W c t : ℕ} (hc : c ≤ W) :
    time W c t ≤ 5200*(W+1)^2*(c.choose t+1) := by
  have he := LightQueryEnumeration.time_bound (t := t) hc
  have hs := LightBoxSum.time_bound W (c.choose t)
  have hp : 1 ≤ (W+1)^2*(c.choose t+1) := Nat.mul_pos (by positivity) (by omega)
  unfold time
  nlinarith

end ThreeSum.LightCanonicalBoxSum
end

section
/-! unit: Submission.ThreeSum.LightSparseQuery (from Submission/Submission/ThreeSum/LightSparseQuery.lean) -/

/-!
# A complete sparse Möbius query in the benchmark language

The fixed program constructs every missing-mask layer it uses, evaluates
explicit leaves through source-stage reads, evaluates canonical boxes
through their compact stored stages, adds both contributions, and applies
the outer sign. The exact partition identity proves the resulting Möbius
value. No enumeration, leaf-value, or query-value oracle is assumed.
-/

namespace ThreeSum.LightSparseQuery

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open scoped BigOperators

variable {lim : Limits} {P : Program}

def queryItems (c t : ℕ) : ℕ := layerOffset c t+c.choose t

def magnitudeBound (W stage c t B D : ℕ) : ℕ :=
  (queryItems c t+1)*(2^W*((2^stage*B)*(2^stage*D)))

/-- Width, source cutoff, suffix stage, two prefixes, query cardinality and
mask, missing threshold, two source bases, box cutoff and base, mask buffer,
and polynomial scratch. -/
def body (pExplicit pBoxes pSign : ℕ) : Stmt :=
  (Stmt.seq (
  .call pExplicit [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 14,v 15] 16 ) (Stmt.seq (
  .call pBoxes [v 0,v 12,v 7,v 8,v 9,v 13,v 14,v 15] 17 ) (Stmt.seq (
  .set 18 ((Expr.op Op.add (v 16 ) ( v 17))) ) (
  .call pSign [v 18,v 7] 0
))))

def time (W c t : ℕ) : ℕ :=
  LightExplicitSum.time W c t+LightCanonicalBoxSum.time W c t+LightSign.time W+80

theorem meets {pMain pExplicit pBoxes pSign pEnum pLeafSum pBoxSum : ℕ}
    (hmain : P[pMain]? = some (body pExplicit pBoxes pSign))
    (hExplicit : P[pExplicit]? = some (LightExplicitSum.body pEnum pLeafSum))
    (hBoxes : P[pBoxes]? = some (LightCanonicalBoxSum.body pEnum pBoxSum))
    (hSign : P[pSign]? = some LightSign.body)
    (CE : LightExplicitSum.Procs P pEnum pLeafSum)
    (CB : LightCanonicalBoxSum.Procs P pEnum pBoxSum)
    {μ : ℕ → ℤ} {W cut stage t baseL baseR boxCut boxBase maskBase work B D d : ℕ}
    (Q preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ maskBase)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ maskBase)
    (hdataBox : boxBase+(W+1)*downsetCap W boxCut ≤ maskBase)
    (hmasks : maskBase+queryItems Q.card t ≤ work)
    (hspace : work+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : (magnitudeBound W stage Q.card t B D : ℤ) ≤ lim.word)
    (ht : t ≤ Q.card+1) (hboxCut : boxCut ≤ Q.card) (hflags : Q.card-t ≤ boxCut)
    (hdisjL : Disjoint preL Q) (hdisjR : Disjoint preR Q)
    (hcardL : (preL ∪ Q).card ≤ cut) (hcardR : (preR ∪ Q).card ≤ cut)
    (hf : ∀ T, T.card ≤ cut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ cut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hstoredBox : LightBoxStages.StoredThrough μ boxBase boxCut
      (SignedLeaf.value f g stage preL preR) W)
    (hd : d+W+9 ≤ lim.depth) :
    Meets lim P pMain d
      [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,Q.card,subsetMask Q,
        t,baseL,baseR,boxCut,boxBase,maskBase,work] μ (time W Q.card t)
      (fun r μ' =>
        r = Subset.mobius (fun S => SubsetStages.stageValue f stage (preL ∪ S)*
          SubsetStages.stageValue g stage (preR ∪ S)) Q ∧
        KeptBut μ μ' work maskBase (queryItems Q.card t)) := by
  have hQcard : Q.card ≤ W := by simpa using Finset.card_le_univ Q
  have hboxW : boxCut ≤ W := hboxCut.trans hQcard
  have hoff : layerOffset Q.card t ≤ queryItems Q.card t := by unfold queryItems; omega
  have hchoose : Q.card.choose t ≤ queryItems Q.card t := by unfold queryItems; omega
  have hpow : 1 ≤ (2^W : ℕ) := Nat.one_le_pow' W 1
  have hproduct : (2^stage*B)*(2^stage*D) ≤ 2^W*((2^stage*B)*(2^stage*D)) :=
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos W)
  have hfullBound : 2^W*((2^stage*B)*(2^stage*D)) ≤ magnitudeBound W stage Q.card t B D :=
    Nat.le_mul_of_pos_left _ (by unfold queryItems; omega)
  have heBound : (layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) ≤
      magnitudeBound W stage Q.card t B D :=
    Nat.mul_le_mul (Nat.succ_le_succ hoff) hproduct
  have hbBound : Q.card.choose t*(2^W*((2^stage*B)*(2^stage*D))) ≤
      magnitudeBound W stage Q.card t B D :=
    Nat.mul_le_mul_right _ (hchoose.trans (Nat.le_succ _))
  have hExplicitWord : (((layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast heBound : (((layerOffset Q.card t+1)*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤
      (magnitudeBound W stage Q.card t B D : ℤ)).trans hvalueWord
  have hBoxWord : ((Q.card.choose t*(2^W*((2^stage*B)*(2^stage*D))) : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast hbBound : ((Q.card.choose t*(2^W*((2^stage*B)*(2^stage*D))) : ℕ) : ℤ) ≤
      (magnitudeBound W stage Q.card t B D : ℤ)).trans hvalueWord
  have hCL : preL.card+Q.card ≤ cut := by rwa [Finset.card_union_of_disjoint hdisjL] at hcardL
  have hCR : preR.card+Q.card ≤ cut := by rwa [Finset.card_union_of_disjoint hdisjR] at hcardR
  have hweight (S : Finset (Fin W)) (hS : S.card ≤ Q.card) :
      |SignedLeaf.value f g stage preL preR S| ≤ (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) := by
    apply SignedLeaf.abs_value_le (cut := cut) f g stage preL preR S hstage
    · exact (Finset.card_union_le preL S).trans (by omega)
    · exact (Finset.card_union_le preR S).trans (by omega)
    · exact hf
    · exact hg
  have htotal : |∑ S ∈ Q.powerset, SignedLeaf.value f g stage preL preR S| ≤ lim.word := by
    have hs : |∑ S ∈ Q.powerset, SignedLeaf.value f g stage preL preR S| ≤
        ((2^Q.card*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) := by
      calc
        _ ≤ ∑ S ∈ Q.powerset, |SignedLeaf.value f g stage preL preR S| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _S ∈ Q.powerset, (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) :=
          Finset.sum_le_sum fun S hS => hweight S (Finset.card_le_card (Finset.mem_powerset.mp hS))
        _ = _ := by simp [Nat.cast_mul]
    have hn : 2^Q.card*((2^stage*B)*(2^stage*D)) ≤ magnitudeBound W stage Q.card t B D :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hQcard)).trans hfullBound
    have hz : ((2^Q.card*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤
        (magnitudeBound W stage Q.card t B D : ℤ) := by exact_mod_cast hn
    exact hs.trans (hz.trans hvalueWord)
  apply Meets.of_body hmain
  unfold body time
  have he := LightExplicitSum.meets (d := d+1) (μ := μ) (t := t)
    (baseL := baseL) (baseR := baseR) (maskBase := maskBase) (work := work)
    hExplicit CE Q preL preR f g hw hcut hstage hdataL hdataR (by omega) hspace hword hExplicitWord ht
    hdisjL hdisjR hcardL hcardR hf hg hstoredL hstoredR (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (he _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen he ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro explicit μ₁ ⟨heValue,hkeepE⟩; try with_unfolding_none refine Ends.skip ?_))
  have hstoredBox₁ : LightBoxStages.StoredThrough μ₁ boxBase boxCut
      (SignedLeaf.value f g stage preL preR) W := by
    intro j hj S hS
    have hr := subsetRank_lt hS
    have hm := Nat.mul_le_mul_right (downsetCap W boxCut) (Nat.succ_le_succ hj)
    have ha : LightBoxStages.stageBase boxBase (downsetCap W boxCut) j+subsetRank S < maskBase := by
      unfold LightBoxStages.stageBase
      simp only [Nat.succ_mul] at hm hdataBox
      omega
    exact (hkeepE _ ⟨by omega,Or.inl ha⟩).trans (hstoredBox j hj S hS)
  have hb := LightCanonicalBoxSum.meets (d := d+1) (μ := μ₁) (t := t)
    (base := boxBase) (maskBase := maskBase) (work := work)
    hBoxes CB Q (SignedLeaf.value f g stage preL preR) hw hboxW hdataBox (by omega) hspace hword hBoxWord
    ht hflags (fun S hS => hweight S (hS.trans hboxCut)) hstoredBox₁ (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hb ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro boxes μ₂ ⟨hbValue,hkeepB⟩; try with_unfolding_none refine Ends.skip ?_))
  have hsum : explicit+boxes = ∑ S ∈ Q.powerset, SignedLeaf.value f g stage preL preR S := by
    rw [heValue,hbValue]
    exact (ExplicitLayers.sparse_identity Q (SignedLeaf.value f g stage preL preR) t).symm
  have htotalSides := abs_le.mp htotal
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (∑ S ∈ Q.powerset, SignedLeaf.value f g stage preL preR S) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsum, ]; first | omega | (ring_nf; omega)) | omega | (simp [hsum] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hsum] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hs := LightSign.meets (d := d+1) (μ := μ₂) (e := Q.card) hSign hw (by omega) htotal
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSign.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSign.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSign.time] <;> omega)
      on_goal -1 => (rintro res μ₃ ⟨hres,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₃
  refine ⟨hres.trans (SignedLeaf.mobius_eq_signed_sum f g stage preL preR Q).symm,?_⟩
  intro i hi
  exact (hkeepB i ⟨hi.1,by rcases hi.2 with h | h <;> omega⟩).trans
    (hkeepE i ⟨hi.1,by rcases hi.2 with h | h <;> omega⟩)

def program : Program :=
  [body 1 2 22,LightExplicitSum.body 3 6,LightCanonicalBoxSum.body 3 7,
    LightQueryEnumeration.body 4 5,LightQueryWeights.body 17 20,LightSubsetEnumeration.body 5,
    LightLeafSum.body 8,LightBoxSum.body 9,LightSignedLeaf.body 10 22,
    LightQueryBox.body 11 10,LightStageLookup.body 12 13,LightMaskMinimum.body 17 20,
    LightDownsetSize.body 14 19,LightDownsetAddress.body 14 19,LightSubsetSetup.body 15 17 18,
    buildBody 16 21,fillBody,powTableBody,rankBody 18,LightSubsetOffset.body,
    LightMaskErase.body 20,rowBody 23,LightSign.body,LightArray.linearBody]

def explicitProcs : LightExplicitSum.Procs program 3 6 where
  pWeights := 4
  pPowers := 17
  pErase := 20
  pCore := 5
  pLeaf := 8
  pLookup := 10
  pSign := 22
  pSize := 12
  pAddress := 13
  pSetup := 14
  pBuild := 15
  pFill := 16
  pRow := 21
  pLinear := 23
  pRank := 18
  pOffset := 19
  enumerate := rfl
  weights := rfl
  erase := rfl
  core := rfl
  sum := rfl
  leaf := rfl
  lookup := rfl
  sign := rfl
  size := rfl
  address := rfl
  table := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  offset := rfl

def boxProcs : LightCanonicalBoxSum.Procs program 3 7 where
  pWeights := 4
  pPowers := 17
  pErase := 20
  pCore := 5
  pBox := 9
  pMinimum := 11
  pLookup := 10
  pSize := 12
  pAddress := 13
  pSetup := 14
  pBuild := 15
  pFill := 16
  pRow := 21
  pLinear := 23
  pRank := 18
  pOffset := 19
  enumerate := rfl
  weights := rfl
  erase := rfl
  core := rfl
  sum := rfl
  box := rfl
  minimum := rfl
  lookup := rfl
  size := rfl
  address := rfl
  table := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  offset := rfl

theorem program_meets    {μ : ℕ → ℤ} {W cut stage t baseL baseR boxCut boxBase maskBase work B D d : ℕ}
    (Q preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ W) (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W cut ≤ maskBase)
    (hdataR : baseR+(W+1)*downsetCap W cut ≤ maskBase)
    (hdataBox : boxBase+(W+1)*downsetCap W boxCut ≤ maskBase)
    (hmasks : maskBase+queryItems Q.card t ≤ work)
    (hspace : work+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : (magnitudeBound W stage Q.card t B D : ℤ) ≤ lim.word)
    (ht : t ≤ Q.card+1) (hboxCut : boxCut ≤ Q.card) (hflags : Q.card-t ≤ boxCut)
    (hdisjL : Disjoint preL Q) (hdisjR : Disjoint preR Q)
    (hcardL : (preL ∪ Q).card ≤ cut) (hcardR : (preR ∪ Q).card ≤ cut)
    (hf : ∀ T, T.card ≤ cut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ cut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL cut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR cut g W)
    (hstoredBox : LightBoxStages.StoredThrough μ boxBase boxCut
      (SignedLeaf.value f g stage preL preR) W)
    (hd : d+W+9 ≤ lim.depth) :
    Meets lim program 0 d
      [W,cut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,Q.card,subsetMask Q,
        t,baseL,baseR,boxCut,boxBase,maskBase,work] μ (time W Q.card t)
      (fun r μ' =>
        r = Subset.mobius (fun S => SubsetStages.stageValue f stage (preL ∪ S)*
          SubsetStages.stageValue g stage (preR ∪ S)) Q ∧
        KeptBut μ μ' work maskBase (queryItems Q.card t)) :=
  meets rfl rfl rfl rfl explicitProcs boxProcs Q preL preR f g hw hcut hstage
    hdataL hdataR hdataBox hmasks hspace hword hvalueWord ht hboxCut hflags hdisjL hdisjR
    hcardL hcardR hf hg hstoredL hstoredR hstoredBox hd

theorem time_bound {W c t : ℕ} (hc : c ≤ W) (ht : t ≤ c+1) :
    time W c t ≤ 14000*(W+1)^3*(queryItems c t+1) := by
  have he := LightExplicitSum.time_bound (c := c) (by omega : t ≤ W+1)
  have hb := LightCanonicalBoxSum.time_bound (t := t) hc
  have ho : layerOffset c t+1 ≤ queryItems c t+1 := by unfold queryItems; omega
  have hh : c.choose t+1 ≤ queryItems c t+1 := by unfold queryItems; omega
  have hp : (W+1)^2 ≤ (W+1)^3 := by nlinarith
  have he' := he.trans (Nat.mul_le_mul_left (8200*(W+1)^3) ho)
  have hb' := hb.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 5200 hp) hh)
  have hpos : 1 ≤ queryItems c t+1 := by omega
  unfold time LightSign.time
  nlinarith

end ThreeSum.LightSparseQuery
end

section
/-! unit: Submission.ThreeSum.MaskUnion (from Submission/Submission/ThreeSum/MaskUnion.lean) -/

/-! # Exact width-scan invariants for general mask union -/

namespace ThreeSum.MaskUnion

open Finset ThreeSum.SubsetAddress

/-- Bits of `B` below the scan position have been added to `A`. -/
def scanSet {W : ℕ} (A B : Finset (Fin W)) (j : ℕ) : Finset (Fin W) :=
  A ∪ (B ∩ BoxStages.initialCoords W j)

@[simp] theorem scanSet_zero {W : ℕ} (A B : Finset (Fin W)) : scanSet A B 0 = A := by
  simp [scanSet]

@[simp] theorem scanSet_all {W : ℕ} (A B : Finset (Fin W)) : scanSet A B W = A ∪ B := by
  simp [scanSet]

theorem scanSet_succ_mem {W j : ℕ} (A B : Finset (Fin W)) (hj : j < W)
    (hb : (⟨j,hj⟩ : Fin W) ∈ B) :
    scanSet A B (j+1) = insert ⟨j,hj⟩ (scanSet A B j) := by
  rw [scanSet,BoxStages.prefix_succ hj]
  change A ∪ (B ∩ insert ⟨j,hj⟩ (BoxStages.initialCoords W j)) = _
  rw [Finset.inter_insert_of_mem hb,Finset.union_insert]
  rfl

theorem scanSet_succ_notMem {W j : ℕ} (A B : Finset (Fin W)) (hj : j < W)
    (hb : (⟨j,hj⟩ : Fin W) ∉ B) : scanSet A B (j+1) = scanSet A B j := by
  rw [scanSet,BoxStages.prefix_succ hj]
  change A ∪ (B ∩ insert ⟨j,hj⟩ (BoxStages.initialCoords W j)) = _
  rw [Finset.inter_insert_of_notMem hb]
  rfl

theorem current_mem_iff {W j : ℕ} (A B : Finset (Fin W)) (hj : j < W) :
    (⟨j,hj⟩ : Fin W) ∈ scanSet A B j ↔ (⟨j,hj⟩ : Fin W) ∈ A := by
  simp [scanSet,BoxStages.mem_prefix]

theorem scanSet_succ_already {W j : ℕ} (A B : Finset (Fin W)) (hj : j < W)
    (hb : (⟨j,hj⟩ : Fin W) ∈ B) (ha : (⟨j,hj⟩ : Fin W) ∈ A) :
    scanSet A B (j+1) = scanSet A B j := by
  rw [scanSet_succ_mem A B hj hb]
  exact Finset.insert_eq_of_mem ((current_mem_iff A B hj).mpr ha)

theorem scanSet_card_succ_new {W j : ℕ} (A B : Finset (Fin W)) (hj : j < W)
    (hb : (⟨j,hj⟩ : Fin W) ∈ B) (ha : (⟨j,hj⟩ : Fin W) ∉ A) :
    (scanSet A B (j+1)).card = (scanSet A B j).card+1 := by
  rw [scanSet_succ_mem A B hj hb,Finset.card_insert_of_notMem]
  exact fun h => ha ((current_mem_iff A B hj).mp h)

theorem scanSet_mask_succ_new {W j : ℕ} (A B : Finset (Fin W)) (hj : j < W)
    (hb : (⟨j,hj⟩ : Fin W) ∈ B) (ha : (⟨j,hj⟩ : Fin W) ∉ A) :
    subsetMask (scanSet A B (j+1)) = subsetMask (scanSet A B j)+2^j := by
  have hn : (⟨j,hj⟩ : Fin W) ∉ scanSet A B j := fun h => ha ((current_mem_iff A B hj).mp h)
  rw [scanSet_succ_mem A B hj hb,MaskDifference.subsetMask_sum,Finset.sum_insert hn,
    MaskDifference.subsetMask_sum]
  exact Nat.add_comm _ _

end ThreeSum.MaskUnion
end

section
/-! unit: Submission.ThreeSum.LightMaskUnion (from Submission/Submission/ThreeSum/LightMaskUnion.lean) -/

/-!
# General mask union and its cardinality on the bounded-word machine

The program tests each coordinate using the checked bit-deletion routine.
It constructs its own powers table, adds each new bit once, and writes the
union cardinality to one output cell. It never visits an ambient cube.
-/

namespace ThreeSum.LightMaskUnion

open Light ThreeSum.SubsetAddress ThreeSum.MaskErase ThreeSum.LightSubsetAddress
open MaskUnion

variable {lim : Limits} {P : Program}

def roundBody (pErase : ℕ) : Stmt :=
  (Stmt.seq (
  .call pErase [v 0,v 9,v 3,v 0,v 5] 10 ) (Stmt.seq (
  .call pErase [v 0,v 9,v 2,v 0,v 5] 11 ) (
  .ite ((Cond.lt (v 10 ) ( v 3)))
    (.ite ((Cond.lt (v 11 ) ( v 2))) .skip
      ((Stmt.seq (.set 7 ((Expr.op Op.add (v 7 ) ( k 1))) ) ( .set 8 ((Expr.op Op.add (v 8 ) ( M ((Expr.op Op.add (v 5 ) ( v 9))))))))))
    .skip
)))

/-- Width, first cardinality and mask, second mask, cardinality output,
power-table scratch. The return value is the union mask. -/
def body (pPowers pErase : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPowers [v 5,(Expr.op Op.add (v 0 ) ( k 1)),k 2] 6 ) (Stmt.seq (
  .set 7 (v 1) ) (Stmt.seq (
  .set 8 (v 2) ) (Stmt.seq (
  .for 9 (v 0) (roundBody pErase) ) (Stmt.seq (
  .store (v 4) (v 7) ) (
  .set 0 (v 8)
))))))

def time (W : ℕ) : ℕ :=
  powTableTime (W+1)+W*(2*LightMaskErase.time W+180)+200

def Inv {W : ℕ} (μ : ℕ → ℤ) (A B : Finset (Fin W))
    (dst work : ℕ) (powRet : ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ eB eA : ℤ,
    σ = ⟨frame [W,A.card,subsetMask A,subsetMask B,dst,work,powRet,
      (scanSet A B j).card,subsetMask (scanSet A B j),j,eB,eA],μ⟩

theorem meets {pMain pPowers pErase : ℕ}
    (hmain : P[pMain]? = some (body pPowers pErase))
    (hPowers : P[pPowers]? = some powTableBody)
    (hErase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {W dst work d : ℕ} (A B : Finset (Fin W))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst+1 ≤ work)
    (hspace : work+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hd : d+W+1 ≤ lim.depth) :
    Meets lim P pMain d [W,A.card,subsetMask A,subsetMask B,dst,work] μ (time W)
      (fun r μ' => r = (subsetMask (A ∪ B) : ℤ) ∧
        μ' dst = ((A ∪ B).card : ℤ) ∧ Powers μ' work W ∧
        KeptBut μ μ' work dst 1) := by
  have hbase : (2 : ℤ) ≤ lim.word := by
    have hh : (2^1 : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by exact_mod_cast hh : (2 : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
  have hcard (S : Finset (Fin W)) : S.card ≤ W := by
    simpa using Finset.card_le_univ S
  have hmask (S : Finset (Fin W)) : (subsetMask S : ℤ) ≤ lim.word := by
    have hn := (Nat.le_of_lt (subsetMask_isMask S).1).trans
      (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (Nat.le_succ W))
    exact (by exact_mod_cast hn : (subsetMask S : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
  have hAcard := hcard A
  have hAmask := hmask A
  have hBmask := hmask B
  apply Meets.of_body hmain
  unfold body time
  have hp := powTable_meets (d := d+1) (μ := μ) (dst := work)
    (L := W+1) (b := 2) hPowers hw hspace (by
      intro i hi
      have hh : (2^i : ℕ) ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) hi
      exact (by exact_mod_cast hh : ((2^i : ℕ) : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hp ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro powRet μ₁ ⟨hpow,hkept⟩; try with_unfolding_none refine Ends.skip ?_))
  have hpowers := powers_of_segment hpow
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (A.card : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask A : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := W*(2*LightMaskErase.time W+160)+20)
    (Q := Inv μ₁ A B dst work powRet W)
    (Inv μ₁ A B dst work powRet) W (2*LightMaskErase.time W+140)
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    refine ⟨0,0,?_⟩
    simp [update_frame_setLocal]
    change frame [(W : ℤ),A.card,subsetMask A,subsetMask B,dst,work,powRet,A.card,subsetMask A,0] =
      frame ([(W : ℤ),A.card,subsetMask A,subsetMask B,dst,work,powRet,A.card,subsetMask A,0] ++ [0,0])
    exact (frame_append_zeros _ 2).symm
  case round =>
    rintro j _ hj _ ⟨eB,eA,rfl⟩
    have hcurrentCard := hcard (scanSet A B j)
    have hcurrentMask := hmask (scanSet A B j)
    have hnextCard := hcard (scanSet A B (j+1))
    have hnextMask := hmask (scanSet A B (j+1))
    have hcB := LightMaskErase.meets hErase μ₁ hw hspace hword hpowers
      W j (subsetMask B) le_rfl (Nat.le_of_lt hj) (subsetMask_isMask B).1
      (d+1) (by omega)
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcB _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcB ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro erasedB μ₂ ⟨herasedB,hmemB⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    have hcA := LightMaskErase.meets hErase μ₁ hw hspace hword hpowers
      W j (subsetMask A) le_rfl (Nat.le_of_lt hj) (subsetMask_isMask A).1
      (d+1) (by omega)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcA _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcA ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro erasedA μ₂ ⟨herasedA,hmemA⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₂
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((eraseMask W j (subsetMask B) : ℤ) < (subsetMask B : ℤ)) (fun hbitB => ?_) (fun hnbitB => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, herasedB, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [herasedB, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, herasedB, LightMaskErase.time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hb : (⟨j,hj⟩ : Fin W) ∈ B :=
        (eraseMask_lt_iff B ⟨j,hj⟩).mp (by exact_mod_cast hbitB)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((eraseMask W j (subsetMask A) : ℤ) < (subsetMask A : ℤ)) (fun hbitA => ?_) (fun hnbitA => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, herasedA, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [herasedA, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, herasedA, LightMaskErase.time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      · have ha : (⟨j,hj⟩ : Fin W) ∈ A :=
          (eraseMask_lt_iff A ⟨j,hj⟩).mp (by exact_mod_cast hbitA)
        have he := scanSet_succ_already A B hj hb ha
        apply Ends.skip
        exact ⟨by simp,erasedB,erasedA,by simp [update_frame_setLocal,he]⟩
      · have ha : (⟨j,hj⟩ : Fin W) ∉ A := by
          intro hh
          exact hnbitA (by exact_mod_cast (eraseMask_lt_iff A ⟨j,hj⟩).mpr hh)
        have hc := scanSet_card_succ_new A B hj hb ha
        have hm := scanSet_mask_succ_new A B hj hb ha
        have hread := hpowers j (Nat.le_of_lt hj)
        have hsum : (subsetMask (scanSet A B j) : ℤ)+μ₁ (work+j) =
            (subsetMask (scanSet A B (j+1)) : ℤ) := by
          rw [hread,hm]
          simp only [Nat.cast_add]
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((scanSet A B (j+1)).card : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hc, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hc, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hc, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask (scanSet A B (j+1)) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsum, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hsum, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hsum, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
        exact ⟨by simp,erasedB,erasedA,by simp [update_frame_setLocal]⟩
    · have hb : (⟨j,hj⟩ : Fin W) ∉ B := by
        intro hh
        exact hnbitB (by exact_mod_cast (eraseMask_lt_iff B ⟨j,hj⟩).mpr hh)
      have he := scanSet_succ_notMem A B hj hb
      apply Ends.skip
      exact ⟨by simp,erasedB,erasedA,by simp [update_frame_setLocal,he]⟩
  case done =>
    intro σ _ h
    exact h
  case bound =>
    rintro j _ hj _ ⟨eB,eA,rfl⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨eB,eA,rfl⟩
    have hc := hcard (A ∪ B)
    have hm := hmask (A ∪ B)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst ((A ∪ B).card : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (subsetMask (A ∪ B) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,by simp,?_,?_⟩
    · intro i hi
      change Function.update μ₁ dst ((A ∪ B).card : ℤ) (work+i) = _
      rw [Function.update_of_ne (by omega)]
      exact hpowers i hi
    · intro i hi
      change Function.update μ₁ dst ((A ∪ B).card : ℤ) i = _
      rw [Function.update_of_ne (by omega)]
      exact hkept i (Or.inl hi.1)

def program : Program := [body 1 2,powTableBody,LightMaskErase.body 2]

theorem program_meets {μ : ℕ → ℤ} {W dst work d : ℕ} (A B : Finset (Fin W))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst+1 ≤ work)
    (hspace : work+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hd : d+W+1 ≤ lim.depth) :
    Meets lim program 0 d [W,A.card,subsetMask A,subsetMask B,dst,work] μ (time W)
      (fun r μ' => r = (subsetMask (A ∪ B) : ℤ) ∧
        μ' dst = ((A ∪ B).card : ℤ) ∧ Powers μ' work W ∧
        KeptBut μ μ' work dst 1) :=
  meets rfl rfl rfl A B hw hdst hspace hword hd

theorem time_bound (W : ℕ) : time W ≤ 800*(W+1)^2 := by
  unfold time powTableTime LightMaskErase.time
  nlinarith

end ThreeSum.LightMaskUnion
end


