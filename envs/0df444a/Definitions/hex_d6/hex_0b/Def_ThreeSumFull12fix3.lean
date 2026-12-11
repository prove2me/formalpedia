-- Prove2me | Definitions.hex_d6.hex_0b.Def_ThreeSumFull12fix3
-- name    : ThreeSumFull12fix3
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T02:25:35.205827+00:00
-- url     : https://prove2.me/theorems/d60b583f-369a-5721-8913-a673964496b3
-- title:
--   ThreeSumFull12fix3
-- statement:
--   ThreeSumFull12fix3 is a continuation chunk in the ThreeSum development, following the published chunk 11fix3b. It continues the three-sum construction with the same statements and proofs as the staged 12fix3 development, repointed to import the published 11fix3b predecessor.
-- source:
--   Local v4.33.1 port; see handoffs/threesum/12fix3/chunk_12fix3.lean (gate run181).

import Definitions.hex_f2.hex_ac.Def_ThreeSumFull11fix3b
import Mathlib
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Image
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Data.List.FinRange

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightReportingSuffixTable (from Submission/Submission/ThreeSum/LightReportingSuffixTable.lean) -/

/-!
# Concrete box-leaf preprocessing over the shrinking suffix ground set

Each local cardinality layer is actually enumerated at width V and evaluated
against the width-W source transforms. The exponentially sized storage and
enumeration are downsetCap V boxCut; W occurs only in polynomial overhead.
-/

namespace ThreeSum.LightReportingSuffixTable

open Light ThreeSum.SubsetAddress ThreeSum.LightZetaCell
open ThreeSum.LightPascal ThreeSum.LightSubsetAddress ReportingHostSuffix

variable {lim : Limits} {P : Program}

def enumBudget (V cut : ℕ) : ℕ := 800*(V+1)*(downsetCap V cut+1)
def batchBudget (W V cut : ℕ) : ℕ := 9400*(W+1)^2*(downsetCap V cut+1)
def roundBudget (W V cut : ℕ) : ℕ := enumBudget V cut+batchBudget W V cut+90

def roundBody (pEnumSetup pBatch : ℕ) : Stmt :=
  (Stmt.seq (
  .call pEnumSetup [v 8,v 15,v 13,v 14] 16 ) (
  .call pBatch [v 0,v 1,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 15,v 16,v 13,
    v 10,v 11,v 12,v 14] 17
))

def body (pEnumSetup pBatch : ℕ) : Stmt :=
  .for 15 ((Expr.op Op.add (v 2 ) ( k 1))) (roundBody pEnumSetup pBatch)

def time (W V cut : ℕ) : ℕ := (cut+1)*(roundBudget W V cut+20)+20

def Inv {W V offset : ℕ} (hfit : offset+V ≤ W) (μ : ℕ → ℤ)
    (sourceCut boxCut stage baseL baseR dst maskBase work : ℕ)
    (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ (n r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [W,sourceCut,boxCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
      V,2^offset,baseL,baseR,dst,maskBase,work,j,n,r],μ'⟩ ∧
    KeptBut μ μ' maskBase dst (downsetCap V boxCut) ∧
    TableAt μ' dst boxCut (LightSignedLeafTable.stageValues μ dst j (leafWeight hfit f g stage preL preR))

theorem meets {pMain pEnumSetup pEnum pBatch pCell pLeaf pAddress : ℕ}
    (hmain : P[pMain]? = some (body pEnumSetup pBatch))
    (C : LightSignedLeafCell.Procs P pLeaf pAddress)
    (hEnumSetup : P[pEnumSetup]? = some (LightSubsetEnumerationSetup.body C.pPowers pEnum))
    (hEnum : P[pEnum]? = some (LightSubsetEnumeration.body pEnum))
    (hBatch : P[pBatch]? = some (LightReportingSuffixBatch.body pCell))
    (hCell : P[pCell]? = some (LightReportingSuffixCell.body pLeaf pAddress))
    {μ : ℕ → ℤ} {W V offset sourceCut boxCut stage baseL baseR dst maskBase work B D d : ℕ}
    (hfit : offset+V ≤ W) (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : sourceCut ≤ W) (hboxCut : boxCut ≤ V)
    (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W sourceCut ≤ maskBase)
    (hdataR : baseR+(W+1)*downsetCap W sourceCut ≤ maskBase)
    (hdst : dst+downsetCap V boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap V boxCut ≤ work)
    (hsepL : Apart baseL ((W+1)*downsetCap W sourceCut) dst (downsetCap V boxCut))
    (hsepR : Apart baseR ((W+1)*downsetCap W sourceCut) dst (downsetCap V boxCut))
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word)
    (hpreL : preL.card+boxCut ≤ sourceCut) (hpreR : preR.card+boxCut ≤ sourceCut)
    (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL sourceCut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR sourceCut g W)
    (hd : d+W+9 ≤ lim.depth) :
    Meets lim P pMain d
      [W,sourceCut,boxCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        V,2^offset,baseL,baseR,dst,maskBase,work] μ (time W V boxCut)
      (fun _ μ' => TableAt μ' dst boxCut (leafWeight hfit f g stage preL preR) ∧
        KeptBut μ μ' maskBase dst (downsetCap V boxCut)) := by
  have hV : V ≤ W := by omega
  have hword₀ : ((2^(V+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : (2^(V+1) : ℕ) ≤ (W+1)*2^(W+1) :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (by omega)).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    exact (by exact_mod_cast hh : ((2^(V+1) : ℕ) : ℤ) ≤
      (((W+1)*2^(W+1) : ℕ) : ℤ)).trans hword
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv hfit μ sourceCut boxCut stage baseL baseR dst maskBase work preL preR f g)
    (boxCut+1) (roundBudget W V boxCut) ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,0,μ,?_,SameOn.refl,?_⟩
    · simp [update_frame_setLocal]
      change frame [(W : ℤ),sourceCut,boxCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        V,2^offset,baseL,baseR,dst,maskBase,work,0] =
        frame ([(W : ℤ),sourceCut,boxCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
          V,2^offset,baseL,baseR,dst,maskBase,work,0] ++ [0,0])
      exact (frame_append_zeros _ 2).symm
    · intro S hS
      simp [LightSignedLeafTable.stageValues]
  case round =>
    rintro j _ hj _ ⟨n,r,μ',rfl,hkept,hout⟩
    have hjcut : j ≤ boxCut := by omega
    have hchoose := LightZetaPass.choose_le_cap hboxCut hjcut
    have hsourceL : LightZetaStages.StoredThrough μ' baseL sourceCut f W :=
      LightSignedLeafBatch.storedThrough_of_on hstoredL (by
        intro i hi₀ hi₁
        exact hkept i ⟨by omega,by omega⟩)
    have hsourceR : LightZetaStages.StoredThrough μ' baseR sourceCut g W :=
      LightSignedLeafBatch.storedThrough_of_on hstoredR (by
        intro i hi₀ hi₁
        exact hkept i ⟨by omega,by omega⟩)
    have hen := LightSubsetEnumerationSetup.meets (d := d+1) hEnumSetup C.setup.powers hEnum
      (μ := μ') (L := V) (k := j) (dst := maskBase) (work := work)
      hw (by omega) hword₀ (by omega) (by omega) (by omega)
    have hentime : LightSubsetEnumerationSetup.time V j ≤ enumBudget V boxCut :=
      (LightSubsetEnumerationSetup.time_bound V j).trans
        (Nat.mul_le_mul_left (800*(V+1)) (Nat.succ_le_succ hchoose))
    unfold roundBody roundBudget
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hen.mono_time hentime) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hen.mono_time hentime) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, enumBudget, batchBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [enumBudget, batchBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, enumBudget, batchBudget] <;> omega)
      on_goal -1 => (rintro count μ₁ ⟨hcount,hseg,hpowers,henkept⟩; try with_unfolding_none refine Ends.skip ?_))
    have hsourceL₁ : LightZetaStages.StoredThrough μ₁ baseL sourceCut f W :=
      LightSignedLeafBatch.storedThrough_of_on hsourceL (by
        intro i hi₀ hi₁
        exact henkept i ⟨by omega,Or.inl (by omega)⟩)
    have hsourceR₁ : LightZetaStages.StoredThrough μ₁ baseR sourceCut g W :=
      LightSignedLeafBatch.storedThrough_of_on hsourceR (by
        intro i hi₀ hi₁
        exact henkept i ⟨by omega,Or.inl (by omega)⟩)
    have hb := LightReportingSuffixBatch.meets (d := d+1) hBatch hCell C hfit
      (enumerateLayer V j) preL preR f g hw hcut hstage (by omega) (by omega) (by omega)
      (by rw [enumerateLayer_length]; omega) hsepL hsepR (Or.inr hdst)
      hspace hword hproductWord hpreL hpreR hf hg hsourceL₁ hsourceR₁ hseg
      (fun m hm => (mem_enumerateLayer V j m).mp hm) hjcut (by omega)
    have hbtime : LightReportingSuffixBatch.time W V (enumerateLayer V j).length ≤ batchBudget W V boxCut := by
      rw [enumerateLayer_length]
      exact (LightReportingSuffixBatch.time_bound hV (V.choose j)).trans
        (Nat.mul_le_mul_left (9400*(W+1)^2) (Nat.succ_le_succ hchoose))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((hb.mono_time hbtime) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (hb.mono_time hbtime) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcount, enumerateLayer_length, enumBudget, batchBudget, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcount, enumerateLayer_length, enumBudget, batchBudget] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcount, enumerateLayer_length, enumBudget, batchBudget] <;> omega)
      on_goal -1 => (rintro res μ₂ ⟨hnew,hbkept⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,count,res,μ₂,?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · intro i hi
      exact (hbkept i ⟨by omega,hi.2⟩).trans
        ((henkept i ⟨by omega,Or.inl hi.1⟩).trans (hkept i hi))
    · intro T hT
      have hr := subsetRank_lt hT
      have hn := hnew T hT
      rw [LightSignedLeafBatch.values_layer] at hn
      have hbefore : μ₁ (dst+subsetRank T) = μ' (dst+subsetRank T) :=
        henkept _ ⟨by omega,Or.inl (by omega)⟩
      by_cases heq : T.card = j
      · have hlt : T.card < j+1 := by omega
        simpa only [LightSignedLeafTable.stageValues,heq,ite_true,show j < j+1 by omega] using hn
      · rw [if_neg heq,hbefore,hout T hT] at hn
        have hlt : T.card < j+1 ↔ T.card < j := by omega
        simpa only [LightSignedLeafTable.stageValues,hlt] using hn
  case done =>
    rintro _ _ ⟨n,r,μ',rfl,hkept,hout⟩
    refine ⟨?_,hkept⟩
    intro T hT
    simpa only [LightSignedLeafTable.stageValues,show T.card < boxCut+1 by omega,ite_true] using hout T hT
  case bound =>
    rintro j _ hj _ ⟨n,r,μ',rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program := LightSignedBoxSetup.program ++
  [LightReportingSuffixCell.body 6 10,LightReportingSuffixBatch.body 25,body 3 26]

def procs : LightSignedLeafCell.Procs program 6 10 where
  pUnion := 7
  pLookup := 8
  pSign := 19
  pSize := 9
  pSetup := 11
  pBuild := 12
  pFill := 13
  pRow := 15
  pLinear := 24
  pPowers := 14
  pRank := 16
  pOffset := 17
  pErase := 18
  leaf := rfl
  union := rfl
  lookup := rfl
  sign := rfl
  size := rfl
  address := rfl
  setup := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  offset := rfl
  erase := rfl

theorem time_bound {W V cut : ℕ} (hV : V ≤ W) (hcut : cut ≤ V) :
    time W V cut ≤ 12000*(W+1)^3*(downsetCap V cut+1) := by
  have hp : 1 ≤ (W+1)^2*(downsetCap V cut+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlin : V+1 ≤ (W+1)^2 := by nlinarith
  have hsmall := Nat.mul_le_mul_right (downsetCap V cut+1) hlin
  have hb : roundBudget W V cut+20 ≤ 11000*((W+1)^2*(downsetCap V cut+1)) := by
    unfold roundBudget enumBudget batchBudget
    nlinarith
  have hm := Nat.mul_le_mul_left (cut+1) hb
  have hc := Nat.mul_le_mul_right (11000*((W+1)^2*(downsetCap V cut+1)))
    (Nat.succ_le_succ (hcut.trans hV))
  have hp₃ : 1 ≤ (W+1)^3*(downsetCap V cut+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold time
  calc
    _ ≤ (W+1)*(11000*((W+1)^2*(downsetCap V cut+1)))+20 :=
      Nat.add_le_add_right (hm.trans hc) 20
    _ = 11000*((W+1)^3*(downsetCap V cut+1))+20 := by ring
    _ ≤ 12000*((W+1)^3*(downsetCap V cut+1)) := by omega
    _ = _ := by ring

end ThreeSum.LightReportingSuffixTable
end

section
/-! unit: Submission.ThreeSum.LightReportingSuffixSetup (from Submission/Submission/ThreeSum/LightReportingSuffixSetup.lean) -/

/-!
# Complete suffix-local box preprocessing, including its own shift factor

The program constructs the mask-lifting power, fills every local compact leaf
through the original global source reads, and builds every local prefix-zeta
stage. Its exponentially sized domain is the residual width V.
-/

namespace ThreeSum.LightReportingSuffixSetup

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
open ReportingHostSuffix

variable {lim : Limits}

def coreBody (pTable pStages : ℕ) : Stmt :=
  (Stmt.seq (
  .call pTable [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14] 15 ) (
  .call pStages [v 8,v 2,v 12,v 13,v 14] 0
))

def body (pPowers pCore : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPowers [v 14,(Expr.op Op.add (v 9 ) ( k 1)),k 2] 15 ) (Stmt.seq (
  .set 16 (M ((Expr.op Op.add (v 14 ) ( v 9)))) ) (
  .call pCore [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 16,v 10,v 11,v 12,v 13,v 14] 0
)))

def program : Program := LightReportingSuffixTable.program ++ [coreBody 27 2,body 14 28]

def procs : LightSignedLeafCell.Procs program 6 10 where
  pUnion := 7
  pLookup := 8
  pSign := 19
  pSize := 9
  pSetup := 11
  pBuild := 12
  pFill := 13
  pRow := 15
  pLinear := 24
  pPowers := 14
  pRank := 16
  pOffset := 17
  pErase := 18
  leaf := rfl
  union := rfl
  lookup := rfl
  sign := rfl
  size := rfl
  address := rfl
  setup := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  offset := rfl
  erase := rfl

def coreTime (W V cut : ℕ) : ℕ := LightReportingSuffixTable.time W V cut+LightBoxStages.time V cut+70
def time (W V cut offset : ℕ) : ℕ := powTableTime (offset+1)+coreTime W V cut+100

theorem core_meets {μ : ℕ → ℤ} {W V offset sourceCut boxCut stage baseL baseR boxBase maskBase work B D d : ℕ}
    (hfit : offset+V ≤ W) (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : sourceCut ≤ W) (hboxCut : boxCut ≤ V)
    (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W sourceCut ≤ boxBase)
    (hdataR : baseR+(W+1)*downsetCap W sourceCut ≤ boxBase)
    (hbox : boxBase+(V+1)*downsetCap V boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap V boxCut ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^V*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word)
    (hpreL : preL.card+boxCut ≤ sourceCut) (hpreR : preR.card+boxCut ≤ sourceCut)
    (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL sourceCut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR sourceCut g W)
    (hd : d+W+10 ≤ lim.depth) :
    Meets lim program 28 d
      [W,sourceCut,boxCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        V,2^offset,baseL,baseR,boxBase,maskBase,work] μ (coreTime W V boxCut)
      (fun _ μ' =>
        LightBoxStages.StoredThrough μ' boxBase boxCut (leafWeight hfit f g stage preL preR) V ∧
        LightZetaStages.StoredThrough μ' baseL sourceCut f W ∧
        LightZetaStages.StoredThrough μ' baseR sourceCut g W ∧
        KeptBut μ μ' maskBase boxBase ((V+1)*downsetCap V boxCut)) := by
  have hV : V ≤ W := by omega
  have hcap : downsetCap V boxCut ≤ (V+1)*downsetCap V boxCut :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hproductWord : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤ lim.word := by
    have hh : (2^stage*B)*(2^stage*D) ≤ 2^V*((2^stage*B)*(2^stage*D)) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    exact (by exact_mod_cast hh : (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) ≤
      ((2^V*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ)).trans hvalueWord
  have hleafBound : ∀ S, S.card ≤ boxCut →
      |leafWeight hfit f g stage preL preR S| ≤ (((2^stage*B)*(2^stage*D) : ℕ) : ℤ) := by
    intro S hS
    apply leafWeight_abs_le (sourceCut := sourceCut) hfit f g preL preR S hstage
    · have he := Finset.card_union_le preL (liftSet hfit S)
      rw [liftSet_card] at he
      exact he.trans ((Nat.add_le_add_left hS _).trans hpreL)
    · have he := Finset.card_union_le preR (liftSet hfit S)
      rw [liftSet_card] at he
      exact he.trans ((Nat.add_le_add_left hS _).trans hpreR)
    · exact hf
    · exact hg
  apply Meets.of_body (p := 28) (by rfl : program[28]? = some (coreBody 27 2))
  unfold coreBody coreTime
  have hl := LightReportingSuffixTable.meets (P := program) (pMain := 27)
    (pEnumSetup := 3) (pEnum := 20) (pBatch := 26) (pCell := 25) (d := d+1) (μ := μ)
    rfl procs rfl rfl rfl rfl hfit preL preR f g hw hcut hboxCut hstage
    (by omega) (by omega) (by omega) hmasks (Or.inl hdataL) (Or.inl hdataR)
    hspace hword hproductWord hpreL hpreR hf hg hstoredL hstoredR (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hl ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingSuffixTable.time, LightBoxStages.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingSuffixTable.time, LightBoxStages.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingSuffixTable.time, LightBoxStages.time] <;> omega)
      on_goal -1 => (rintro leafRet μ₁ ⟨hleaves,hkeepLeaf⟩; try with_unfolding_none refine Ends.skip ?_))
  have hb := LightBoxStages.meets (P := program) (pMain := 2) (pSize := 9) (pPass := 21)
    (pEnumSetup := 3) (pEnum := 20) (pBatch := 22) (pCell := 23) (d := d+1) (μ := μ₁)
    rfl procs.size rfl rfl rfl rfl rfl procs.setup procs.offset procs.erase
    (leafWeight hfit f g stage preL preR) hw hboxCut hbox hmasks
    (LightReportingSuffixCell.small_space hV hspace) (LightReportingSuffixCell.small_word hV hword)
    hvalueWord hleaves hleafBound (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hb ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightReportingSuffixTable.time, LightBoxStages.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightReportingSuffixTable.time, LightBoxStages.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightReportingSuffixTable.time, LightBoxStages.time] <;> omega)
      on_goal -1 => (rintro boxRet μ₂ ⟨hboxes,hkeepBox⟩; try with_unfolding_none refine Ends.skip ?_))
  have hkept : KeptBut μ μ₂ maskBase boxBase ((V+1)*downsetCap V boxCut) := by
    intro i hi
    exact (hkeepBox i hi).trans (hkeepLeaf i ⟨hi.1,by omega⟩)
  refine ⟨hboxes,?_,?_,hkept⟩
  · apply LightSignedLeafBatch.storedThrough_of_on hstoredL
    intro i hi₀ hi₁
    exact hkept i ⟨by omega,Or.inl (by omega)⟩
  · apply LightSignedLeafBatch.storedThrough_of_on hstoredR
    intro i hi₀ hi₁
    exact hkept i ⟨by omega,Or.inl (by omega)⟩

theorem program_meets {μ : ℕ → ℤ} {W V offset sourceCut boxCut stage baseL baseR boxBase maskBase work B D d : ℕ}
    (hfit : offset+V ≤ W) (preL preR : Finset (Fin W)) (f g : Finset (Fin W) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : sourceCut ≤ W) (hboxCut : boxCut ≤ V)
    (hstage : stage ≤ W)
    (hdataL : baseL+(W+1)*downsetCap W sourceCut ≤ boxBase)
    (hdataR : baseR+(W+1)*downsetCap W sourceCut ≤ boxBase)
    (hbox : boxBase+(V+1)*downsetCap V boxCut ≤ maskBase)
    (hmasks : maskBase+downsetCap V boxCut ≤ work)
    (hspace : work+1+tableSize W+(W+1) ≤ lim.space)
    (hword : (((W+1)*2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^V*((2^stage*B)*(2^stage*D)) : ℕ) : ℤ) ≤ lim.word)
    (hpreL : preL.card+boxCut ≤ sourceCut) (hpreR : preR.card+boxCut ≤ sourceCut)
    (hf : ∀ T, T.card ≤ sourceCut → |f T| ≤ B)
    (hg : ∀ T, T.card ≤ sourceCut → |g T| ≤ D)
    (hstoredL : LightZetaStages.StoredThrough μ baseL sourceCut f W)
    (hstoredR : LightZetaStages.StoredThrough μ baseR sourceCut g W)
    (hd : d+W+11 ≤ lim.depth) :
    Meets lim program 29 d
      [W,sourceCut,boxCut,stage,preL.card,subsetMask preL,preR.card,subsetMask preR,
        V,offset,baseL,baseR,boxBase,maskBase,work] μ (time W V boxCut offset)
      (fun _ μ' =>
        LightBoxStages.StoredThrough μ' boxBase boxCut (leafWeight hfit f g stage preL preR) V ∧
        LightZetaStages.StoredThrough μ' baseL sourceCut f W ∧
        LightZetaStages.StoredThrough μ' baseR sourceCut g W ∧
        KeptBut μ μ' maskBase boxBase ((V+1)*downsetCap V boxCut)) := by
  have hpowWord (j : ℕ) (hj : j ≤ offset+1) : ((2^j : ℕ) : ℤ) ≤ lim.word := by
    have hm : 2^j ≤ (W+1)*2^(W+1) :=
      (Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) (by omega)).trans
        (Nat.le_mul_of_pos_left _ (by omega))
    exact (by exact_mod_cast hm : ((2^j : ℕ) : ℤ) ≤
      (((W+1)*2^(W+1) : ℕ) : ℤ)).trans hword
  apply Meets.of_body (p := 29) (by rfl : program[29]? = some (body 14 28))
  unfold body time
  have hp := powTable_meets (P := program) (p := 14) (d := d+1) (μ := μ)
    (dst := work) (L := offset+1) (b := 2) rfl hw (by omega) hpowWord
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hp _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hp ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, coreTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, coreTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, coreTime] <;> omega)
      on_goal -1 => (rintro powRet μ₁ ⟨hpowers,hkeepPowers⟩; try with_unfolding_none refine Ends.skip ?_))
  have hpower := powers_of_segment hpowers
  have hread : μ₁ (work+offset) = ((2^offset : ℕ) : ℤ) := hpower offset le_rfl
  have hreadInt : μ₁ (work+offset) = (2 : ℤ)^offset := by simpa using hread
  have hpWord := hpowWord offset (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (2^offset : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hread, hreadInt, powTableTime, coreTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hread, hreadInt, powTableTime, coreTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hread, hreadInt, powTableTime, coreTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hstoredL₁ := LightSignedLeafBatch.storedThrough_of_on hstoredL
    (by intro i _ hi; exact hkeepPowers i (Or.inl (by omega)))
  have hstoredR₁ := LightSignedLeafBatch.storedThrough_of_on hstoredR
    (by intro i _ hi; exact hkeepPowers i (Or.inl (by omega)))
  have hcore := core_meets (d := d+1) (μ := μ₁) hfit preL preR f g hw hcut hboxCut hstage
    hdataL hdataR hbox hmasks hspace hword hvalueWord hpreL hpreR hf hg hstoredL₁ hstoredR₁ (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcore _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcore ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, coreTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, coreTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, coreTime] <;> omega)
      on_goal -1 => (rintro res μ₂ ⟨hboxes,hL,hR,hkeepCore⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hboxes,hL,hR,?_⟩
  intro i hi
  exact (hkeepCore i hi).trans (hkeepPowers i (Or.inl (by omega)))

theorem coreTime_bound {W V cut : ℕ} (hV : V ≤ W) (hcut : cut ≤ V) :
    coreTime W V cut ≤ 19000*(W+1)^4*(downsetCap V cut+1) := by
  have hl := LightReportingSuffixTable.time_bound hV hcut
  have hb := LightBoxStages.time_bound hcut
  have hp : (W+1)^3 ≤ (W+1)^4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hv := Nat.pow_le_pow_left (Nat.succ_le_succ hV) 4
  have hm := Nat.mul_le_mul_right (downsetCap V cut+1) (Nat.mul_le_mul_left 12000 hp)
  have hn := Nat.mul_le_mul_right (downsetCap V cut+1) (Nat.mul_le_mul_left 6000 hv)
  have hpos : 1 ≤ (W+1)^4*(downsetCap V cut+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold coreTime
  nlinarith

theorem time_bound {W V cut offset : ℕ} (hfit : offset+V ≤ W) (hcut : cut ≤ V) :
    time W V cut offset ≤ 20000*(W+1)^4*(downsetCap V cut+1) := by
  have hc := coreTime_bound (by omega : V ≤ W) hcut
  have hp : W+1 ≤ (W+1)^4 := by
    simpa using (Nat.pow_le_pow_right (by omega : 1 ≤ W+1) (by decide : 1 ≤ 4))
  have hm := Nat.le_mul_of_pos_right ((W+1)^4) (by omega : 0 < downsetCap V cut+1)
  unfold time powTableTime
  nlinarith

end ThreeSum.LightReportingSuffixSetup
end

section
/-! unit: Submission.ThreeSum.ReportingHostSuffixCosts (from Submission/Submission/ThreeSum/ReportingHostSuffixCosts.lean) -/

/-! # The actual local box construction is charged to the suffix binomial layer -/

namespace ThreeSum.ReportingHostSuffixCosts

open ThreeSum.SubsetAddress ThreeSum.LightBlockQuery ThreeSum.BlockIndexedQuery
open scoped BigOperators

theorem choose_le_cut {V j cut : ℕ} (hj : j ≤ cut) (hhalf : cut ≤ V/2) :
    V.choose j ≤ V.choose cut := by
  induction cut,hj using Nat.le_induction with
  | base => exact le_rfl
  | succ cut hj ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem downsetCap_le_layer {V cut : ℕ} (hhalf : cut ≤ V/2) :
    downsetCap V cut ≤ (cut+1)*V.choose cut := by
  have hcut : cut ≤ V := hhalf.trans (Nat.div_le_self _ _)
  simp only [downsetCap,Nat.min_eq_left hcut,layerOffset]
  calc
    _ ≤ ∑ _j ∈ Finset.range (cut+1), V.choose cut := by
      apply Finset.sum_le_sum
      intro j hj
      exact choose_le_cut (by have := Finset.mem_range.mp hj; omega) hhalf
    _ = _ := by simp

theorem downsetCap_add_one_le_layer {V cut : ℕ} (hhalf : cut ≤ V/2) :
    downsetCap V cut+1 ≤ (V+2)*V.choose cut := by
  have hcut : cut ≤ V := hhalf.trans (Nat.div_le_self _ _)
  have hp := Nat.choose_pos hcut
  have hd := downsetCap_le_layer hhalf
  have hm := Nat.mul_le_mul_right (V.choose cut) (Nat.succ_le_succ hcut)
  nlinarith

theorem storedCells_le_layer {V cut : ℕ} (hhalf : cut ≤ V/2) :
    (V+1)*downsetCap V cut ≤ (V+1)*(cut+1)*V.choose cut := by
  have hm := Nat.mul_le_mul_left (V+1) (downsetCap_le_layer hhalf)
  simpa only [Nat.mul_assoc] using hm

theorem setup_time_le_layer {W V offset cut : ℕ} (hfit : offset+V ≤ W)
    (hhalf : cut ≤ V/2) :
    LightReportingSuffixSetup.time W V cut offset ≤ 40000*(W+1)^5*V.choose cut := by
  have hcut : cut ≤ V := hhalf.trans (Nat.div_le_self _ _)
  have ht := LightReportingSuffixSetup.time_bound hfit hcut
  have hd := downsetCap_add_one_le_layer hhalf
  have hm := Nat.mul_le_mul_left (20000*(W+1)^4) hd
  have hv : V+2 ≤ 2*(W+1) := by omega
  have hm₂ := Nat.mul_le_mul_left (20000*(W+1)^4)
    (Nat.mul_le_mul_right (V.choose cut) hv)
  calc
    _ ≤ 20000*(W+1)^4*((V+2)*V.choose cut) := ht.trans hm
    _ ≤ 20000*(W+1)^4*((2*(W+1))*V.choose cut) := hm₂
    _ = _ := by ring

theorem suffix_width_eq (h J k : ℕ) :
    suffixStage J (512*h) k = 256*residualSize h J k := by
  unfold suffixStage residualSize
  ring

theorem block_setup_time_le_layer {h J k cut : ℕ} (hk : k ≤ J)
    (hcut : cut ≤ residualSize h J k) :
    LightReportingSuffixSetup.time (width h J) (suffixStage J (512*h) k) cut (k*(512*h)) ≤
      40000*(width h J+1)^5*(256*residualSize h J k).choose cut := by
  have hhalf : cut ≤ suffixStage J (512*h) k/2 := by
    rw [suffix_width_eq]
    omega
  calc
    _ ≤ 40000*(width h J+1)^5*(suffixStage J (512*h) k).choose cut :=
      setup_time_le_layer (W := width h J) (V := suffixStage J (512*h) k)
        (offset := k*(512*h)) (ReportingHostSuffix.block_fit hk) hhalf
    _ = _ := by rw [suffix_width_eq]

end ThreeSum.ReportingHostSuffixCosts
end

section
/-! unit: Submission.ThreeSum.BlockSourceSharing (from Submission/Submission/ThreeSum/BlockSourceSharing.lean) -/

/-!
# Exact sharing of source transforms and the encoder ledger

Source stages are indexed by a source band and an occurrence vector. The
output subset and the three-valued A lift do not enter the source function.
Compact table and zeta charges below match the existing `encoderCount`
without introducing a factor for all complete global outputs.
-/

namespace ThreeSum.BlockSourceSharing

open BlockEncoding GlobalEncoding BlockIndexedQuery SubsetAddress
open Scales TrimScales CostLedger StageBounds

theorem leftSource_eq_of_occurrences {β : Type*} [Fintype β] [DecidableEq β]
    {h J : ℕ} (P : ℤ) (B : Finset β) (b : β → ℤ) {q q' : GlobalOutput h J}
    (he : outputOccurrences q = outputOccurrences q') :
    leftSource P B b q = leftSource P B b q' := by
  unfold leftSource
  rw [he]

theorem rightSource_eq_of_occurrences {β : Type*} [Fintype β] [DecidableEq β]
    {h J : ℕ} (P d : ℤ) (B : Finset β) (b : β → ℤ) {q q' : GlobalOutput h J}
    (he : outputOccurrences q = outputOccurrences q') :
    rightSource P d B b q = rightSource P d B b q' := by
  unfold rightSource
  rw [he]

theorem stored_left_reuse {β : Type*} [Fintype β] [DecidableEq β]
    {h J base cut : ℕ} {μ : ℕ → ℤ} (P : ℤ) (B : Finset β) (b : β → ℤ)
    {q q' : GlobalOutput h J} (he : outputOccurrences q = outputOccurrences q')
    (hs : LightZetaStages.StoredThrough μ base cut (leftSource P B b q) (J*(512*h))) :
    LightZetaStages.StoredThrough μ base cut (leftSource P B b q') (J*(512*h)) := by
  rw [← leftSource_eq_of_occurrences P B b he]
  exact hs

theorem stored_right_reuse {β : Type*} [Fintype β] [DecidableEq β]
    {h J base cut : ℕ} {μ : ℕ → ℤ} (P d : ℤ) (B : Finset β) (b : β → ℤ)
    {q q' : GlobalOutput h J} (he : outputOccurrences q = outputOccurrences q')
    (hs : LightZetaStages.StoredThrough μ base cut (rightSource P d B b q) (J*(512*h))) :
    LightZetaStages.StoredThrough μ base cut (rightSource P d B b q') (J*(512*h)) := by
  rw [← rightSource_eq_of_occurrences P d B b he]
  exact hs

theorem occurrence_card (h J : ℕ) : Fintype.card (Occurrences h J) = scheduleSize h^J := by
  simp only [Occurrences,Occurrence,Fintype.card_fun,Fintype.card_fin]

theorem occurrence_card_eq_scheduleCount (n : ℕ) :
    Fintype.card (Occurrences (microHalf (inputBits n)) (blockCount (inputBits n))) = scheduleCount n := by
  rw [occurrence_card,scheduleCount,replicatedHalf,localLength,scheduleSize_eq_length]

theorem width_eq (n : ℕ) :
    blockCount (inputBits n)*(512*microHalf (inputBits n)) = 256*mu n := by
  unfold mu totalSize microSize microHalf
  ring

theorem cutoff_eq (n : ℕ) :
    2*microHalf (inputBits n)*blockCount (inputBits n) = mu n := by
  unfold mu totalSize microSize microHalf
  ring

theorem downset_le_fullOutputs (n : ℕ) :
    downsetCap (256*mu n) (mu n) ≤ (mu n+1)*fullOutputs n :=
  ReportingHostSuffixCosts.downsetCap_le_layer (by omega)

theorem downset_add_one_le_fullOutputs (n : ℕ) :
    downsetCap (256*mu n) (mu n)+1 ≤ (256*mu n+2)*fullOutputs n :=
  ReportingHostSuffixCosts.downsetCap_add_one_le_layer (by omega)

def sourceCells (n : ℕ) : ℕ :=
  2*bandCount n*scheduleCount n*downsetCap (256*mu n) (mu n)

theorem sourceCells_le_encoderCount (n : ℕ) :
    sourceCells n ≤ (mu n+1)*encoderCount n := by
  calc
    _ ≤ 2*bandCount n*scheduleCount n*((mu n+1)*fullOutputs n) :=
      Nat.mul_le_mul_left _ (downset_le_fullOutputs n)
    _ = _ := by unfold encoderCount; ring

def zetaWork (n : ℕ) : ℕ :=
  2*bandCount n*scheduleCount n*LightZetaStages.time (256*mu n) (mu n)

theorem zetaWork_le_encoderCount (n : ℕ) :
    zetaWork n ≤ 12000*(256*mu n+1)^5*encoderCount n := by
  have ht := LightZetaStages.time_bound (show mu n ≤ 256*mu n by omega)
  have hd := downset_add_one_le_fullOutputs n
  have hh : LightZetaStages.time (256*mu n) (mu n) ≤
      12000*(256*mu n+1)^5*fullOutputs n := by
    calc
      _ ≤ 6000*(256*mu n+1)^4*((256*mu n+2)*fullOutputs n) :=
        ht.trans (Nat.mul_le_mul_left _ hd)
      _ ≤ 6000*(256*mu n+1)^4*((2*(256*mu n+1))*fullOutputs n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = _ := by ring
  calc
    _ ≤ 2*bandCount n*scheduleCount n*(12000*(256*mu n+1)^5*fullOutputs n) :=
      Nat.mul_le_mul_left _ hh
    _ = _ := by unfold encoderCount; ring

def gatherWork (n E : ℕ) : ℕ :=
  2*bandCount n*scheduleCount n*LightSourceGather.time (downsetCap (256*mu n) (mu n)) E

theorem gatherWork_le_encoderCount (n E : ℕ) :
    gatherWork n E ≤ 326*(256*mu n+1)*(Nat.log 2 (E+1)+1)*encoderCount n := by
  have ht := LightSourceGather.time_bound (downsetCap (256*mu n) (mu n)) E
  have hd := downset_add_one_le_fullOutputs n
  have hh : LightSourceGather.time (downsetCap (256*mu n) (mu n)) E ≤
      326*(256*mu n+1)*(Nat.log 2 (E+1)+1)*fullOutputs n := by
    calc
      _ ≤ 163*(downsetCap (256*mu n) (mu n)+1)*(Nat.log 2 (E+1)+1) := by nlinarith
      _ ≤ 163*((256*mu n+2)*fullOutputs n)*(Nat.log 2 (E+1)+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 163 hd)
      _ ≤ 163*((2*(256*mu n+1))*fullOutputs n)*(Nat.log 2 (E+1)+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 163 (Nat.mul_le_mul_right _ (by omega)))
      _ = _ := by ring
  calc
    _ ≤ 2*bandCount n*scheduleCount n*(326*(256*mu n+1)*(Nat.log 2 (E+1)+1)*fullOutputs n) :=
      Nat.mul_le_mul_left _ hh
    _ = _ := by unfold encoderCount; ring

end ThreeSum.BlockSourceSharing
end

section
/-! unit: Submission.ThreeSum.LightBlockSourceBatch (from Submission/Submission/ThreeSum/LightBlockSourceBatch.lean) -/

/-!
# Actual shared source-stage catalog over occurrence vectors

One loop iteration constructs one retained bank and its two header pointers.
The original-band histograms and local-cover data are read throughout and
preserved. The semantic occurrence-row contract labels an ordinary physical
array; it does not assume any source-stage computation or output-subset loop.
-/

namespace ThreeSum.LightBlockSourceBatch

open Light BlockEncoding GlobalEncoding BlockIndex BlockCoefficientRows
open SubsetAddress LocalCoverBounds BlockSourceEncoding LightBlockSourceBatchLayout

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

structure BankAt {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    {h J : ℕ} (μ : ℕ → ℤ) (base count cut i : ℕ) (P shift : ℤ)
    (B : Finset β) (b : β → ℤ) (A : Finset γ) (a : γ → ℤ) (q : GlobalOutput h J) : Prop where
  left : LightZetaStages.StoredThrough μ (leftBase base count (J*(512*h)) cut i) cut
    (BlockIndexedQuery.leftSource P B b q) (J*(512*h))
  right : LightZetaStages.StoredThrough μ (rightBase base count (J*(512*h)) cut i) cut
    (BlockIndexedQuery.rightSource P shift A a q) (J*(512*h))
  headerLeft : μ (base+2*i) = (leftBase base count (J*(512*h)) cut i : ℤ)
  headerRight : μ (base+2*i+1) = (rightBase base count (J*(512*h)) cut i : ℤ)

theorem BankAt.of_later {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    {h J base count cut i k : ℕ} {μ ν : ℕ → ℤ} {P shift : ℤ}
    {B : Finset β} {b : β → ℤ} {A : Finset γ} {a : γ → ℤ} {q : GlobalOutput h J}
    (H : BankAt μ base count cut i P shift B b A a q)
    (K : KeptBut μ ν (slot base count (J*(512*h)) cut k) (base+2*k) 2)
    (hik : i < k) (hk : k < count) : BankAt ν base count cut i P shift B b A a q := by
  have hhead := header_end_le_slot (base := base) (W := J*(512*h)) (cut := cut) hk
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj S hS
    have hb := banks_le_left_cell base count (J*(512*h)) cut i j S
    unfold banks at hb
    exact (K _ ⟨left_cell_lt_later hik hj hS,Or.inr (by omega)⟩).trans (H.left j hj S hS)
  · intro j hj S hS
    have hb := banks_le_right_cell base count (J*(512*h)) cut i j S
    unfold banks at hb
    exact (K _ ⟨right_cell_lt_later hik hj hS,Or.inr (by omega)⟩).trans (H.right j hj S hS)
  · exact (K _ ⟨by omega,Or.inl (by omega)⟩).trans H.headerLeft
  · exact (K _ ⟨by omega,Or.inl (by omega)⟩).trans H.headerRight

theorem BankAt.reuse {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    {h J base count cut i : ℕ} {μ : ℕ → ℤ} {P shift : ℤ}
    {B : Finset β} {b : β → ℤ} {A : Finset γ} {a : γ → ℤ} {q q' : GlobalOutput h J}
    (H : BankAt μ base count cut i P shift B b A a q)
    (ho : outputOccurrences q = outputOccurrences q') :
    BankAt μ base count cut i P shift B b A a q' :=
  ⟨BlockSourceSharing.stored_left_reuse P B b ho H.left,
    BlockSourceSharing.stored_right_reuse P shift A a ho H.right,H.headerLeft,H.headerRight⟩

def body (pStep : ℕ) : Stmt :=
  .for 23 (v 16) (
    .call pStep [v 0,v 1,v 2,v 3,v 4,v 5,v 6,(Expr.op Op.add (v 7 ) ( (Expr.op Op.mul (v 23 ) ( v 0)))),
      v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23] 24)

def time (count h J cut : ℕ) : ℕ := count*(LightBlockSourceBatchStep.time h J cut+200)+20

structure Procs (P : Program) (pMain : ℕ) where
  pStep : ℕ
  step : LightBlockSourceBatchStep.Procs P pStep
  main : P[pMain]? = some (body pStep)

def Inv {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (μ : ℕ → ℤ) (h J cut occ maps candidates histL histR sourceHistL sourceHistR base count : ℕ)
    (p shift : ℤ) (B : Finset β) (b : β → ℤ) (A : Finset γ) (a : γ → ℤ)
    (q : ℕ → GlobalOutput h J) (i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame [J,512*h,h,localPrime h,localBucketCap h,cut,modulus h J,occ,maps,candidates,
      histL,histR,sourceHistL,sourceHistR,base,downsetCap (J*(512*h)) cut,count,
      banks base count,stride (J*(512*h)) cut,maskBase base count (J*(512*h)) cut,
      bitBase base count (J*(512*h)) cut,rowOut base count (J*(512*h)) cut,
      work base count (J*(512*h)) cut,i,r],ν⟩ ∧
    (∀ j < i, BankAt ν base count cut j p shift B b A a (q j)) ∧ Kept μ ν base

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {h J cut p NL NR occ maps candidates histL histR sourceHistL sourceHistR
      base count : ℕ} {shift : ℤ}
    (B : Finset β) (b : β → ℤ) (A : Finset γ) (a : γ → ℤ)
    (q : ℕ → GlobalOutput h J) (vL vR : ℕ → ℤ) (eL : Fin NL ≃ B) (eR : Fin NR ≃ A)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+11 ≤ lim.depth)
    (hcut : cut ≤ J*(512*h))
    (hocc : occ+count*J ≤ base) (hmaps : maps+2*(512*h)*scheduleSize h ≤ base)
    (hcandidates : candidates+scheduleSize h ≤ base)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ base)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ base)
    (hsourceHistL : sourceHistL+modulus h J ≤ base)
    (hsourceHistR : sourceHistR+modulus h J ≤ base)
    (hspace : LightBlockSourceRetainedHost.space (work base count (J*(512*h)) cut) h J ≤ lim.space)
    (hword : (LightBlockSourceRetainedHost.word NL NR h J : ℤ) ≤ lim.word)
    (hinputL : ∀ j : Fin NL, vL j.val = b (eL j))
    (hinputR : ∀ j : Fin NR, vR j.val = a (eR j))
    (hhistReadL : ∀ r < modulus h J,
      μ (sourceHistL+r) = (LightBlockSourceRetainedStages.histogram p (modulus h J) 0 vL NL r : ℤ))
    (hhistReadR : ∀ r < modulus h J,
      μ (sourceHistR+r) = (LightBlockSourceRetainedStages.histogram p (modulus h J) shift vR NR r : ℤ))
    (hoccRead : ∀ i < count, ∀ j < J,
      μ (occ+i*J+j) = (occurrenceIndices (outputOccurrences (q i)) j : ℤ))
    (hcover : BlockSourceCoverInput.Input μ h maps candidates histL histR) :
    Meets lim P pMain d
      [J,512*h,h,localPrime h,localBucketCap h,cut,modulus h J,occ,maps,candidates,
        histL,histR,sourceHistL,sourceHistR,base,downsetCap (J*(512*h)) cut,count,
        banks base count,stride (J*(512*h)) cut,maskBase base count (J*(512*h)) cut,
        bitBase base count (J*(512*h)) cut,rowOut base count (J*(512*h)) cut,
        work base count (J*(512*h)) cut]
      μ (time count h J cut) (fun _ ν =>
        (∀ i < count, BankAt ν base count cut i (p : ℤ) shift B b A a (q i)) ∧ Kept μ ν base) := by
  have hs : work base count (J*(512*h)) cut+(J*(512*h)+1) ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hbase : base ≤ lim.space := by
    have hb := banks_le_work base count (J*(512*h)) cut
    unfold banks at hb
    omega
  have hcount : count ≤ lim.space := by
    have hb := banks_le_work base count (J*(512*h)) cut
    unfold banks at hb
    omega
  apply Meets.of_body C.main
  unfold body time
  refine Ends.for (Inv μ h J cut occ maps candidates histL histR sourceHistL sourceHistR base count
    (p : ℤ) shift B b A a q) count (LightBlockSourceBatchStep.time h J cut+192)
    ?start ?round ?done ?bound
  case start =>
    refine ⟨0,μ,?_,?_,fun _ _ => rfl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro j hj; omega
  case round =>
    rintro i _ hi _ ⟨r,ν,rfl,written,kept⟩
    have hrow : occ+i*J+J ≤ base := by
      have hm := Nat.mul_le_mul_right J (show i+1 ≤ count by omega)
      nlinarith
    have hprodNat : i*J ≤ lim.space := by omega
    have hprod : (i : ℤ)*(J : ℤ) ≤ lim.word :=
      (by exact_mod_cast hprodNat : (i : ℤ)*(J : ℤ) ≤ lim.space).trans hw
    have hprodNonneg : (0 : ℤ) ≤ (i : ℤ)*(J : ℤ) := by positivity
    have hcover' := hcover.of_kept kept hmaps hcandidates hleft hright
    have hhistL' : ∀ r < modulus h J,
        ν (sourceHistL+r) = (LightBlockSourceRetainedStages.histogram p (modulus h J) 0 vL NL r : ℤ) := by
      intro r hr
      exact (kept _ (by omega)).trans (hhistReadL r hr)
    have hhistR' : ∀ r < modulus h J,
        ν (sourceHistR+r) = (LightBlockSourceRetainedStages.histogram p (modulus h J) shift vR NR r : ℤ) := by
      intro r hr
      exact (kept _ (by omega)).trans (hhistReadR r hr)
    have hocc' : ∀ j < J, ν (occ+i*J+j) =
        (occurrenceIndices (outputOccurrences (q i)) j : ℤ) := by
      intro j hj
      exact (kept _ (by omega)).trans (hoccRead i hi j hj)
    have hrun := C.step.meets (d := d+1) (μ := ν) (cut := cut) (p := p) (shift := shift)
      (occ := occ+i*J) (maps := maps) (candidates := candidates) (histL := histL) (histR := histR)
      (sourceHistL := sourceHistL) (sourceHistR := sourceHistR) (base := base) (count := count) (i := i)
      B b A a (q i) vL vR eL eR hw (by omega) hcut hi hrow hmaps hcandidates hleft hright
      hsourceHistL hsourceHistR hspace hword hinputL hinputR hhistL' hhistR' hocc' hcover'
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrun _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrun ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro s ν' ⟨storedL,storedR,headL,headR,kept'⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,s,ν',by simp [update_frame_setLocal],?_,?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact (written j hj).of_later kept' hj hi
      · exact ⟨storedL,storedR,headL,headR⟩
    · intro a ha
      have hb := banks_le_slot base count (J*(512*h)) cut i
      unfold banks at hb
      exact (kept' a ⟨by omega,Or.inl (by omega)⟩).trans (kept a ha)
  case done =>
    rintro _ _ ⟨r,ν,rfl,written,kept⟩
    exact ⟨written,kept⟩
  case bound =>
    rintro i _ _ _ ⟨r,ν,rfl,_,_⟩
    simp

end ThreeSum.LightBlockSourceBatch
end

section
/-! unit: Submission.ThreeSum.LightOutputDecodeDivide (from Submission/Submission/ThreeSum/LightOutputDecodeDivide.lean) -/

/-!
# Binary quotient for physical output indices

The existing checked doubling table is reused. During descending
subtraction this routine also accumulates the quotient bits, so its time
is logarithmic in the numerator rather than linear in the quotient.
-/

namespace ThreeSum.LightOutputDecodeDivide

open Light Light.Emod

set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

abbrev Quotient : ℕ := 6

def reduceRound : Stmt :=
  (Stmt.seq (
  .set Count ((Expr.op Op.sub (v Count ) ( k 1))) ) (Stmt.seq (
  .set Quotient ((Expr.op Op.mul (k 2 ) ( v Quotient))) ) (
  .ite ((Cond.le (M ((Expr.op Op.add (v Free ) ( v Count))) ) ( v Rest)))
    ((Stmt.seq (.set Rest ((Expr.op Op.sub (v Rest ) ( M ((Expr.op Op.add (v Free ) ( v Count)))))) ) (
      .set Quotient ((Expr.op Op.add (v Quotient ) ( k 1)))))) .skip
)))

def reduce : Stmt := .while ((Cond.lt (k 0 ) ( v Count))) reduceRound

def body : Stmt :=
  (Stmt.seq (
  .set Rest (v Arg) ) (Stmt.seq (
  .set Count (k 0) ) (Stmt.seq (
  .set Mult (v Modulus) ) (Stmt.seq (
  emodTable ) (Stmt.seq (
  .set Quotient (k 0) ) (Stmt.seq (
  reduce ) (
  .set Arg (v Quotient)
)))))))

def time (a Mo : ℕ) : ℕ := 80*emodRounds a Mo+100
def budget (V : ℕ) : ℕ := 100*(Nat.log 2 (V+1)+2)

variable {lim : Limits} {P : Program} {d : ℕ} {μ ν : ℕ → ℤ} {a Mo V fr : ℕ}

theorem reduce_ends (F : Pre lim Mo V fr) (haV : a ≤ V) {t : ℤ}
    (tab : Table μ ν Mo fr (emodRounds a Mo)) :
    Ends lim P d reduce ⟨frame [a,Mo,fr,a,emodRounds a Mo,t,0],ν⟩
      (60*emodRounds a Mo+4)
      (fun σ => σ = ⟨frame [a,Mo,fr,(a%Mo : ℕ),0,t,(a/Mo : ℕ)],ν⟩) := by
  (obtain ⟨⟩ := id F; )
  have hK := emodRounds_le haV (M := Mo)
  have hgt : a < Mo*2^(emodRounds a Mo) := not_le.mp fun h =>
    absurd ((mul_two_pow_le_iff F.mod_pos).mp h) (lt_irrefl _)
  refine Ends.whileConst (fun i σ => ∃ r q : ℕ,
    σ = ⟨frame [a,Mo,fr,r,(emodRounds a Mo-i : ℕ),t,q],ν⟩ ∧
      r < Mo*2^(emodRounds a Mo-i) ∧ a=q*(Mo*2^(emodRounds a Mo-i))+r)
    (emodRounds a Mo) reduceRound.blockCost ?start ?round ?done
    (by simp [reduceRound]; omega)
  case start => exact ⟨a,0,by simp,by simpa using hgt,by simp⟩
  case done =>
    rintro _ ⟨r,q,rfl,hr,haq⟩
    rw [Nat.sub_self] at hr haq ⊢
    simp only [pow_zero,Nat.mul_one] at hr haq
    have hq : a/Mo=q := by
      rw [haq,Nat.add_comm,Nat.add_mul_div_right _ _ F.mod_pos,Nat.div_eq_of_lt hr,Nat.zero_add]
    have hr' : a%Mo=r := by
      have hh := Nat.div_add_mod a Mo
      rw [hq] at hh
      nlinarith
    exact ⟨by simp; omega,by simp,by rw [hq,hr']; rfl⟩
  case round =>
    rintro i _ hi ⟨r,q,rfl,hr,haq⟩
    obtain ⟨c,hc⟩ : ∃ c, emodRounds a Mo-i=c+1 := ⟨emodRounds a Mo-i-1,by omega⟩
    rw [show emodRounds a Mo-(i+1)=c by omega]
    rw [hc] at hr haq ⊢
    have hcell : ν (fr+c)=((Mo*2^c : ℕ) : ℤ) := tab.1 c (by omega)
    have hmle : Mo*2^c ≤ a := (mul_two_pow_le_iff F.mod_pos).mpr (by omega)
    have hqle : q ≤ a := by
      have hp : 0 < Mo*2^(c+1) := Nat.mul_pos F.mod_pos (Nat.two_pow_pos _)
      have hm := Nat.le_mul_of_pos_right q hp
      omega
    have hrle : r ≤ a := by omega
    have hdouble : Mo*2^(c+1)=Mo*2^c+Mo*2^c := by ring
    rw [hdouble] at hr haq
    generalize Mo*2^c=m at hr haq hcell hmle ⊢
    refine ⟨by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega),by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega),?_⟩
    unfold reduceRound
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (c : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (2*q : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine Ends.iteLast (fun h => ?_) (fun h => ?_)
    · have hmr : m ≤ r := by simp [hcell] at h; omega
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (r-m : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcell, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcell] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcell] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (2*q+1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨r-m,2*q+1,rfl,by omega,?_⟩
      have hs := Nat.sub_add_cancel hmr
      nlinarith
    · have hrm : r < m := by simp [hcell] at h; omega
      exact Ends.skip ⟨r,2*q,rfl,hrm,by nlinarith⟩

theorem meets {pMain : ℕ} (hmain : P[pMain]? = some body)
    (F : Pre lim Mo V fr) (haV : a ≤ V) :
    Meets lim P pMain d [a,Mo,fr] μ (time a Mo)
      (fun q ν => q = ((a/Mo : ℕ) : ℤ) ∧ Kept μ ν fr) := by
  (obtain ⟨⟩ := id F; )
  have hquot : a/Mo ≤ a := Nat.div_le_self _ _
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (a : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (Mo : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.next _ ((Light.Emod.table_ends (P := P) (d := d) (μ := μ)
    (x := (a : ℤ)) F haV).mono le_rfl ?_)
  rintro _ ⟨ν,rfl,tab⟩
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.next _ ((reduce_ends (P := P) (d := d) F haV tab).mono le_rfl ?_)
  rintro _ rfl
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (a/Mo : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  exact ⟨rfl,tab.2⟩

theorem time_le_budget {a Mo V : ℕ} (ha : a ≤ V) : time a Mo ≤ budget V := by
  have hh := emodRounds_le ha (M := Mo)
  unfold time budget
  omega

theorem bounded_meets {pMain : ℕ} (hmain : P[pMain]? = some body)
    (F : Pre lim Mo V fr) (haV : a ≤ V) :
    Meets lim P pMain d [a,Mo,fr] μ (budget V)
      (fun q ν => q = ((a/Mo : ℕ) : ℤ) ∧ Kept μ ν fr) :=
  (meets hmain F haV).mono_time (time_le_budget haV)

def program : Program := [body]

theorem program_meets (F : Pre lim Mo V fr) (haV : a ≤ V) :
    Meets lim program 0 d [a,Mo,fr] μ (budget V)
      (fun q ν => q = ((a/Mo : ℕ) : ℤ) ∧ Kept μ ν fr) := bounded_meets rfl F haV

end ThreeSum.LightOutputDecodeDivide
end

section
/-! unit: Submission.ThreeSum.LightOutputDecodeDigits (from Submission/Submission/ThreeSum/LightOutputDecodeDigits.lean) -/

/-!
# Actual big-endian radix digit arrays

The running quotient is divided by the radix once per coordinate, using
the checked binary quotient routine. Digits are written backwards into a
forward-order array. This works for an arbitrary positive radix, including
the occurrence-only radix used by the shared source catalog.
-/

namespace ThreeSum.LightOutputDecodeDigits

open Light

set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

def body (pDivide : ℕ) : Stmt :=
  (Stmt.seq (
  .set 5 (v 0) ) (Stmt.seq (
  .for 6 (v 1) (
    (Stmt.seq (
    .call pDivide [v 5,v 2,v 4] 7 ) (Stmt.seq (
    .set 8 ((Expr.op Op.sub (v 5 ) ( (Expr.op Op.mul (v 7 ) ( v 2))))) ) (Stmt.seq (
    .store ((Expr.op Op.add (v 3 ) ( (Expr.op Op.sub (Expr.op Op.sub (v 1 ) ( k 1 )) ( v 6))))) (v 8) ) (
    .set 5 (v 7)))))) ) (
  .set 0 (v 5)
)))

def time (J V : ℕ) : ℕ := J*(LightOutputDecodeDivide.budget V+100)+30
def word (V m J : ℕ) : ℕ := 4*V+4*m+4*J+32
def space (work V : ℕ) : ℕ := work+(Nat.log 2 (V+1)+2)

def Inv (μ : ℕ → ℤ) (k J m dst work i : ℕ) (σ : State) : Prop :=
  ∃ (q r : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [k,J,m,dst,work,(k/m^i : ℕ),i,q,r],ν⟩ ∧
    (∀ j < i, ν (dst+J-1-j)=(((k/m^j)%m : ℕ) : ℤ)) ∧
    Kept μ ν dst

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ}
    {k J m dst work V : ℕ}

theorem meets {pMain pDivide : ℕ}
    (hmain : P[pMain]?=some (body pDivide))
    (hdivide : P[pDivide]?=some LightOutputDecodeDivide.body)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hm : 1 ≤ m) (hk : k ≤ V) (hsep : dst+J ≤ work)
    (hspace : space work V ≤ lim.space)
    (hword : (word V m J : ℤ) ≤ lim.word) :
    Meets lim P pMain d [k,J,m,dst,work] μ (time J V)
      (fun r ν => r=((k/m^J : ℕ) : ℤ) ∧
        (∀ j < J, ν (dst+j)=((OutputDecodeOrder.indices m J k).getD j 0 : ℤ)) ∧
        Kept μ ν dst) := by
  have hbudget (x : ℕ) (hx : x ≤ word V m J) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hVWord := hbudget V (by unfold word; omega)
  have hkWord : (k : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hk).trans hVWord
  have hmWord := hbudget m (by unfold word; omega)
  have hJWord := hbudget J (by unfold word; omega)
  have h1Word := hbudget 1 (by unfold word; omega)
  have hwork : work ≤ lim.space := by unfold space at hspace; omega
  have hfr : Light.Emod.Pre lim m V work := by
    refine ⟨hm,hw,?_,hspace⟩
    have hh := hbudget (4*V+4*m+16) (by unfold word; omega)
    exact_mod_cast hh
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (k : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (T := J*(LightOutputDecodeDivide.budget V+100)+6)
    (Q := Inv μ k J m dst work J) (Inv μ k J m dst work) J
    (LightOutputDecodeDivide.budget V+92) ?start ?round ?done ?bound) ?finish
  case start =>
    refine ⟨0,0,μ,?_,?_,SameOn.refl⟩
    · simp only [pow_zero,Nat.div_one]
      exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal [k,J,m,dst,work,k] 6 0).trans
          (frame_append_zeros [k,J,m,dst,work,k,0] 2).symm)
    · intro j hj; omega
  case round =>
    rintro i _ hi _ ⟨q,r,ν,rfl,written,kept⟩
    have hrun : k/m^i ≤ V := (Nat.div_le_self _ _).trans hk
    have hqle : (k/m^i)/m ≤ k/m^i := Nat.div_le_self _ _
    have hrem : (k/m^i)%m ≤ V := (Nat.mod_le _ _).trans hrun
    have heq : (k/m^i)/m=k/m^(i+1) := by rw [Nat.div_div_eq_div_mul,pow_succ]
    have hdecomp := Nat.div_add_mod (k/m^i) m
    have hprod : ((k/m^i)/m)*m ≤ V := by rw [Nat.mul_comm]; omega
    have hprodWord : (((k/m^i)/m : ℕ) : ℤ)*(m : ℤ) ≤ lim.word :=
      (by exact_mod_cast hprod : (((k/m^i)/m : ℕ) : ℤ)*(m : ℤ) ≤ (V : ℤ)).trans hVWord
    have hprodNonneg : (0 : ℤ) ≤ (((k/m^i)/m : ℕ) : ℤ)*(m : ℤ) := by positivity
    have hprodWord' : (k : ℤ)/(m : ℤ)^i/(m : ℤ)*(m : ℤ) ≤ lim.word := by
      exact_mod_cast hprodWord
    have hprodNonneg' : (0 : ℤ) ≤ (k : ℤ)/(m : ℤ)^i/(m : ℤ)*(m : ℤ) := by positivity
    have hcurrentWord : (k : ℤ)/(m : ℤ)^i ≤ lim.word := by
      exact_mod_cast (Int.ofNat_le.mpr hrun).trans hVWord
    have hcurrentNonneg : (0 : ℤ) ≤ (k : ℤ)/(m : ℤ)^i := by positivity
    have hremWord' : (k : ℤ)/(m : ℤ)^i%(m : ℤ) ≤ lim.word := by
      exact_mod_cast (Int.ofNat_le.mpr hrem).trans hVWord
    have hremNonneg' : (0 : ℤ) ≤ (k : ℤ)/(m : ℤ)^i%(m : ℤ) :=
      Int.emod_nonneg _ (by omega)
    have hdiff : ((k/m^i : ℕ) : ℤ)-(((k/m^i)/m : ℕ) : ℤ)*(m : ℤ) =
        (((k/m^i)%m : ℕ) : ℤ) := by
      have hh : (m : ℤ)*(((k/m^i)/m : ℕ) : ℤ)+(((k/m^i)%m : ℕ) : ℤ)=
          ((k/m^i : ℕ) : ℤ) := by exact_mod_cast hdecomp
      nlinarith
    have hdiff' : (k : ℤ)/(m : ℤ)^i-(k : ℤ)/(m : ℤ)^i/(m : ℤ)*(m : ℤ)=
        (((k/m^i)%m : ℕ) : ℤ) := by exact_mod_cast hdiff
    have haddr : (dst : ℤ)+(J : ℤ)-1-(i : ℤ)=((dst+J-1-i : ℕ) : ℤ) := by omega
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightOutputDecodeDivide.bounded_meets (d := d+1) hdivide hfr hrun) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightOutputDecodeDivide.bounded_meets (d := d+1) hdivide hfr hrun) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro value ν₁ ⟨hv,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((k/m^i)%m : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv, hdiff, hdiff', ]; first | omega | (ring_nf; omega)) | omega | (simp [hv, hdiff, hdiff'] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hv, hdiff, hdiff'] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+J-1-i) ((k/m^i)%m : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, haddr, ]; first | omega | (ring_nf; omega)) | omega | (simp [haddr] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, haddr] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (k/m^(i+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hv, heq, ]; first | omega | (ring_nf; omega)) | omega | (simp [hv, heq] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hv, heq] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,value,((k/m^i)%m : ℕ),
      Function.update ν₁ (dst+J-1-i) (((k/m^i)%m : ℕ) : ℤ),
      by simp [update_frame_setLocal],?_,?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Function.update_of_ne (by omega),hkeep _ (by omega)]
        exact written j hj
      · simp
    · intro a ha
      rw [Function.update_of_ne (by omega),hkeep _ (by omega),kept _ ha]
  case done =>
    rintro _ _ ⟨q,r,ν,rfl,written,kept⟩
    exact ⟨q,r,ν,rfl,written,kept⟩
  case bound =>
    rintro i _ _ _ ⟨q,r,ν,rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case finish =>
    rintro _ ⟨q,r,ν,rfl,written,kept⟩
    have hrun : k/m^J ≤ V := (Nat.div_le_self _ _).trans hk
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (k/m^J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨rfl,?_,kept⟩
    intro j hj
    have ht : J-1-j < J := by omega
    have he := OutputDecodeOrder.indices_getD_reverse m J k ht
    have hwritten := written (J-1-j) ht
    have hcoord : J-1-(J-1-j)=j := by omega
    have haddress : dst+J-1-(J-1-j)=dst+j := by omega
    rw [hcoord] at he
    rw [haddress] at hwritten
    simpa only [he] using hwritten

def program : Program := [body 1,LightOutputDecodeDivide.body]

theorem program_meets
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hm : 1 ≤ m) (hk : k ≤ V) (hsep : dst+J ≤ work)
    (hspace : space work V ≤ lim.space)
    (hword : (word V m J : ℤ) ≤ lim.word) :
    Meets lim program 0 d [k,J,m,dst,work] μ (time J V)
      (fun r ν => r=((k/m^J : ℕ) : ℤ) ∧
        (∀ j < J, ν (dst+j)=((OutputDecodeOrder.indices m J k).getD j 0 : ℤ)) ∧
        Kept μ ν dst) := meets rfl rfl hw hd hm hk hsep hspace hword

end ThreeSum.LightOutputDecodeDigits
end

section
/-! unit: Submission.ThreeSum.LightSourceOccurrenceArray (from Submission/Submission/ThreeSum/LightSourceOccurrenceArray.lean) -/

/-!
# Actual big-endian occurrence-vector array

The finite loop decodes each physical bank index once, using the verified
logarithmic quotient routine. Its contiguous rows contain exactly J radix
digits. The shared source catalog consumes these rows without supplying an
enumeration oracle or running a loop over output subsets.
-/

namespace ThreeSum.LightSourceOccurrenceArray

open Light OutputDecodeOrder

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

def body (pDigits : ℕ) : Stmt :=
  .for 5 (v 0) (
    .call pDigits [v 5,v 1,v 2,(Expr.op Op.add (v 3 ) ( (Expr.op Op.mul (v 5 ) ( v 1)))),v 4] 6)

def time (N J : ℕ) : ℕ := N*(LightOutputDecodeDigits.time J N+150)+10

def Inv (μ : ℕ → ℤ) (N J m dst work i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [N,J,m,dst,work,i,r],ν⟩ ∧
    (∀ j < i, ∀ s < J, ν (dst+j*J+s)=((indices m J j).getD s 0 : ℤ)) ∧
    Kept μ ν dst

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pDigits pDivide : ℕ}
    (hmain : P[pMain]?=some (body pDigits))
    (hdigits : P[pDigits]?=some (LightOutputDecodeDigits.body pDivide))
    (hdivide : P[pDivide]?=some LightOutputDecodeDivide.body)
    {μ : ℕ → ℤ} {N J m dst work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth) (hm : 1 ≤ m)
    (hsep : dst+N*J ≤ work) (hspace : LightOutputDecodeDigits.space work N ≤ lim.space)
    (hword : (LightOutputDecodeDigits.word N m J : ℤ) ≤ lim.word) :
    Meets lim P pMain d [N,J,m,dst,work] μ (time N J) (fun _ ν =>
      (∀ i < N, ∀ j < J, ν (dst+i*J+j)=((indices m J i).getD j 0 : ℤ)) ∧ Kept μ ν dst) := by
  have hwork : work ≤ lim.space := by unfold LightOutputDecodeDigits.space at hspace; omega
  have hNword : (N : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show N ≤ LightOutputDecodeDigits.word N m J by
      unfold LightOutputDecodeDigits.word; omega)).trans hword
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ N J m dst work) N (LightOutputDecodeDigits.time J N+142)
    ?start ?round ?done ?bound
  case start =>
    refine ⟨0,μ,?_,?_,fun _ _ => rfl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro j hj; omega
  case round =>
    rintro i _ hi _ ⟨r,ν,rfl,written,kept⟩
    have hrow : dst+i*J+J ≤ work := by
      have hb := Nat.mul_le_mul_right J (show i+1 ≤ N by omega)
      nlinarith
    have hprod : (i : ℤ)*(J : ℤ) ≤ lim.word :=
      (by exact_mod_cast (show i*J ≤ lim.space by omega) :
        (i : ℤ)*(J : ℤ) ≤ lim.space).trans hw
    have hprodNonneg : (0 : ℤ) ≤ (i : ℤ)*(J : ℤ) := by positivity
    have hrun := LightOutputDecodeDigits.meets (d := d+1) (μ := ν)
      (k := i) (J := J) (m := m) (dst := dst+i*J) (work := work) (V := N)
      hdigits hdivide hw (by omega) hm (by omega) hrow hspace hword
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrun _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrun ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro s ν' ⟨_,row,kept'⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,s,ν',by simp [update_frame_setLocal],?_,?_⟩
    · intro j hj q hq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · have hb := Nat.mul_le_mul_right J (show j+1 ≤ i by omega)
        exact (kept' _ (by nlinarith)).trans (written j hj q hq)
      · exact row q hq
    · intro a ha
      exact (kept' a (by omega)).trans (kept a ha)
  case done =>
    rintro _ _ ⟨r,ν,rfl,written,kept⟩
    exact ⟨written,kept⟩
  case bound =>
    rintro i _ _ _ ⟨r,ν,rfl,_,_⟩
    simp

def program : Program := [body 1,LightOutputDecodeDigits.body 2,LightOutputDecodeDivide.body]

theorem program_meets {μ : ℕ → ℤ} {N J m dst work : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth) (hm : 1 ≤ m)
    (hsep : dst+N*J ≤ work) (hspace : LightOutputDecodeDigits.space work N ≤ lim.space)
    (hword : (LightOutputDecodeDigits.word N m J : ℤ) ≤ lim.word) :
    Meets lim program 0 d [N,J,m,dst,work] μ (time N J) (fun _ ν =>
      (∀ i < N, ∀ j < J, ν (dst+i*J+j)=((indices m J i).getD j 0 : ℤ)) ∧ Kept μ ν dst) :=
  meets rfl rfl rfl hw hd hm hsep hspace hword

theorem program_length : program.length=3 := rfl

theorem time_bound (N J : ℕ) :
    time N J ≤ 300*(N+1)*(J+1)*(Nat.log 2 (N+1)+2) := by
  have hlog : 2 ≤ Nat.log 2 (N+1)+2 := by omega
  have hinner : J*(100*(Nat.log 2 (N+1)+2)+100)+30+150 ≤
      300*(J+1)*(Nat.log 2 (N+1)+2) := by
    have hscale := Nat.mul_le_mul_left J hlog
    nlinarith
  have hc : 10 ≤ 300*(J+1)*(Nat.log 2 (N+1)+2) := by nlinarith
  unfold time LightOutputDecodeDigits.time LightOutputDecodeDivide.budget
  calc
    _ ≤ N*(300*(J+1)*(Nat.log 2 (N+1)+2))+10 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left N hinner) 10
    _ ≤ (N+1)*(300*(J+1)*(Nat.log 2 (N+1)+2)) := by nlinarith
    _ = _ := by ring

end ThreeSum.LightSourceOccurrenceArray
end

section
/-! unit: Submission.ThreeSum.OutputDecodeRecords (from Submission/Submission/ThreeSum/OutputDecodeRecords.lean) -/

/-! # A physical global-record index decodes to the original occurrence and mask rows -/

namespace ThreeSum.OutputDecodeRecords

open GlobalEncoding GlobalKeyEnumeration LocalHashMoments LocalCoverBounds
open OutputDecodeOrder RadixKeyLists

set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

def layerCount (h : ℕ) : ℕ := outputCount (512*h) h
def localCount (h : ℕ) : ℕ := scheduleSize h*layerCount h

theorem layerCount_pos (h : ℕ) : 0 < layerCount h := Nat.choose_pos (by omega)
theorem schedule_pos (h : ℕ) : 0 < scheduleSize h := by
  unfold scheduleSize scheduleLength
  positivity

theorem localCount_pos (h : ℕ) : 0 < localCount h := Nat.mul_pos (schedule_pos h) (layerCount_pos h)

def blockDefault (h : ℕ) : OutputBlock h :=
  (⟨0,schedule_pos h⟩,layerRecord h ⟨0,layerCount_pos h⟩)

def outputDefault (h J : ℕ) : GlobalOutput h J := fun _ => blockDefault h

theorem localRecords_getD {h i : ℕ} (hi : i < localCount h) :
    (localRecords h).getD i (blockDefault h) =
      (⟨i/layerCount h,(Nat.div_lt_iff_lt_mul (layerCount_pos h)).mpr hi⟩,
        layerRecord h ⟨i%layerCount h,Nat.mod_lt _ (layerCount_pos h)⟩) := by
  have hq : i/layerCount h < scheduleSize h := (Nat.div_lt_iff_lt_mul (layerCount_pos h)).mpr hi
  have hr : i%layerCount h < layerCount h := Nat.mod_lt _ (layerCount_pos h)
  have hidx : i/layerCount h*layerCount h+i%layerCount h=i := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod i (layerCount h)
  have hocc : (List.finRange (scheduleSize h)).getD (i/layerCount h) (blockDefault h).1 =
      ⟨i/layerCount h,hq⟩ := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_finRange] using hq)]
    apply Fin.ext
    simp
  have hmask : (layers h).getD (i%layerCount h) (blockDefault h).2 =
      layerRecord h ⟨i%layerCount h,hr⟩ := by
    rw [List.getD_eq_getElem _ _ (by simpa only [layers_length,layerCount] using hr)]
    simp only [layers,List.getElem_ofFn]
  unfold localRecords List.product
  conv_lhs => rw [← hidx]
  rw [getD_flatMap_uniform _ _ (layerCount h) (by simp [layers_length,layerCount])
    (blockDefault h).1 (blockDefault h) (by simpa only [List.length_finRange] using hq) hr]
  rw [hocc,List.getD_map_of_lt _ (by simpa only [layers_length,layerCount] using hr) (blockDefault h).2 (blockDefault h),hmask]

def localIndex (h J k j : ℕ) : ℕ := (indices (localCount h) J k).getD j 0
def occurrenceIndex (h J k j : ℕ) : ℕ := localIndex h J k j/layerCount h
def maskIndex (h J k j : ℕ) : ℕ := localIndex h J k j%layerCount h

theorem localIndex_lt {h J k j : ℕ} (hj : j < J) : localIndex h J k j < localCount h :=
  indices_getD_lt (localCount_pos h) hj

theorem occurrenceIndex_lt {h J k j : ℕ} (hj : j < J) :
    occurrenceIndex h J k j < scheduleSize h :=
  (Nat.div_lt_iff_lt_mul (layerCount_pos h)).mpr (localIndex_lt hj)

theorem maskIndex_lt (h J k j : ℕ) : maskIndex h J k j < layerCount h :=
  Nat.mod_lt _ (layerCount_pos h)

theorem globalRecords_map_ofFn (h J : ℕ) :
    (globalRecords h J).map List.ofFn = tuples (localRecords h) J := by
  simp [globalRecords,List.map_map,Function.comp_def,ofFn_tupleOfList]

theorem globalRecords_length' (h J : ℕ) : (globalRecords h J).length=localCount h^J := by
  rw [globalRecords_length]
  simp only [localCount,layerCount,mul_pow]

theorem globalRecords_getD_ofFn {h J k : ℕ} (hk : k < localCount h^J) :
    List.ofFn ((globalRecords h J).getD k (outputDefault h J)) =
      (tuples (localRecords h) J).getD k [] := by
  have hi : k < (globalRecords h J).length := by rwa [globalRecords_length']
  have he := List.getD_map_of_lt (fun q : GlobalOutput h J => List.ofFn q) hi (outputDefault h J) []
  rw [globalRecords_map_ofFn] at he
  exact he.symm

theorem global_record_block {h J k : ℕ} (hk : k < localCount h^J) (j : Fin J) :
    ((globalRecords h J).getD k (outputDefault h J)) j =
      (localRecords h).getD (localIndex h J k j.val) (blockDefault h) := by
  have hs : List.ofFn ((globalRecords h J).getD k (outputDefault h J)) =
      (indices (localCount h) J k).map (fun i => (localRecords h).getD i (blockDefault h)) := by
    rw [globalRecords_getD_ofFn hk]
    have he := tuples_getD_indices (localRecords h) (blockDefault h)
      (by simpa only [localRecords_length,localCount,layerCount] using localCount_pos h) J k
      (by simpa only [localRecords_length,localCount,layerCount] using hk)
    simpa only [localRecords_length,localCount,layerCount] using he
  have hc := congrArg (fun xs : List (OutputBlock h) => xs.getD j.val (blockDefault h)) hs
  have hleft : (List.ofFn ((globalRecords h J).getD k (outputDefault h J))).getD j.val (blockDefault h) =
      ((globalRecords h J).getD k (outputDefault h J)) j := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt)]
    simp only [List.getElem_ofFn]
  rw [hleft,List.getD_map_of_lt _ (by rw [indices_length]; exact j.isLt) 0 (blockDefault h)] at hc
  exact hc

theorem original_occurrence_index {h J k : ℕ} (hk : k < localCount h^J) (j : Fin J) :
    (((globalRecords h J).getD k (outputDefault h J)) j).1.val = occurrenceIndex h J k j.val := by
  rw [global_record_block hk j,localRecords_getD (localIndex_lt j.isLt)]
  rfl

theorem original_output_mask {h J k : ℕ} (hk : k < localCount h^J) (j : Fin J) :
    SubsetAddress.subsetMask ((((globalRecords h J).getD k (outputDefault h J)) j).2.val) =
      LocalMaskGraph.maskAt (512*h) (2*h) (maskIndex h J k j.val) := by
  rw [global_record_block hk j,localRecords_getD (localIndex_lt j.isLt)]
  exact LocalMaskGraph.subsetMask_setAt (maskIndex_lt h J k j.val)

theorem source_occurrence_index {h J k j : ℕ} (hk : k < localCount h^J) (hj : j < J) :
    BlockCoefficientRows.occurrenceIndices
      (BlockEncoding.outputOccurrences ((globalRecords h J).getD k (outputDefault h J))) j =
        occurrenceIndex h J k j := by
  rw [BlockCoefficientRows.occurrenceIndices_fin _ ⟨j,hj⟩]
  exact original_occurrence_index hk ⟨j,hj⟩

theorem original_global_key {h J k : ℕ} (hk : k < localCount h^J) :
    (globalKeys h J).getD k 0 =
      globalKey ((globalRecords h J).getD k (outputDefault h J)) := by
  rw [globalKeys_eq_map]
  exact List.getD_map_of_lt _ (by rwa [globalRecords_length']) (outputDefault h J) 0

end ThreeSum.OutputDecodeRecords
end

section
/-! unit: Submission.ThreeSum.OutputDecodeOccurrenceCode (from Submission/Submission/ThreeSum/OutputDecodeOccurrenceCode.lean) -/

/-! # Occurrence-only source-bank indices, with first block most significant -/

namespace ThreeSum.OutputDecodeOccurrenceCode

open OutputDecodeOrder OutputDecodeRecords GlobalEncoding

set_option maxHeartbeats 1500000

def code (T M : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | J+1,k => (k%(T*M))/M+T*code T M J (k/(T*M))

theorem last_lt {T M : ℕ} (hT : 0 < T) (hM : 0 < M) (k : ℕ) :
    (k%(T*M))/M < T :=
  (Nat.div_lt_iff_lt_mul hM).mpr (Nat.mod_lt _ (Nat.mul_pos hT hM))

theorem code_lt {T M : ℕ} (hT : 0 < T) (hM : 0 < M) (J k : ℕ) : code T M J k < T^J := by
  induction J generalizing k with
  | zero => simp [code]
  | succ J ih =>
    have hm := Nat.mul_le_mul_left T (show code T M J (k/(T*M))+1 ≤ T^J by exact ih _)
    have hd := last_lt hT hM k
    simp only [Nat.mul_add,Nat.mul_one] at hm
    rw [code,pow_succ']
    omega

theorem code_step (T M i k : ℕ) :
    code T M (i+1) k = code T M i k+T^i*((k/(T*M)^i)%(T*M)/M) := by
  induction i generalizing k with
  | zero => simp [code]
  | succ i ih =>
    change (k%(T*M))/M+T*code T M (i+1) (k/(T*M)) =
      ((k%(T*M))/M+T*code T M i (k/(T*M)))+T^(i+1)*((k/(T*M)^(i+1))%(T*M)/M)
    rw [ih,Nat.div_div_eq_div_mul,pow_succ',pow_succ']
    ring

theorem code_indices {T M : ℕ} (hT : 0 < T) (hM : 0 < M) (J k : ℕ) :
    indices T J (code T M J k) = (indices (T*M) J k).map (fun i => i/M) := by
  induction J generalizing k with
  | zero => rfl
  | succ J ih =>
    have hd := last_lt hT hM k
    have hdiv : code T M (J+1) k/T = code T M J (k/(T*M)) := by
      rw [code,Nat.mul_comm T (code T M J (k/(T*M))),
        Nat.add_mul_div_right _ _ hT,Nat.div_eq_of_lt hd,Nat.zero_add]
    have hmod : code T M (J+1) k%T = (k%(T*M))/M := by
      have hm := Nat.div_add_mod (code T M (J+1) k) T
      rw [hdiv] at hm
      have he : code T M (J+1) k = (k%(T*M))/M+T*code T M J (k/(T*M)) := rfl
      omega
    rw [indices,hdiv,hmod,ih]
    simp only [indices,List.map_append,List.map_cons,List.map_nil]

theorem source_code_lt (h J k : ℕ) :
    code (scheduleSize h) (layerCount h) J k < scheduleSize h^J :=
  code_lt (schedule_pos h) (layerCount_pos h) J k

theorem source_code_coordinate (h J k : ℕ) {j : ℕ} (hj : j < J) :
    (indices (scheduleSize h) J (code (scheduleSize h) (layerCount h) J k)).getD j 0 =
      occurrenceIndex h J k j := by
  rw [code_indices (schedule_pos h) (layerCount_pos h)]
  have hi : j < (indices (scheduleSize h*layerCount h) J k).length := by
    rw [indices_length]
    exact hj
  rw [List.getD_map_of_lt _ hi 0 0]
  rfl

end ThreeSum.OutputDecodeOccurrenceCode
end

section
/-! unit: Submission.ThreeSum.BlockSourceOccurrenceOrder (from Submission/Submission/ThreeSum/BlockSourceOccurrenceOrder.lean) -/

/-!
# Exact source-bank order and reuse by decoded global outputs

A source-bank row is the big-endian radix expansion of its physical index.
Its representative carries a fixed legal output subset solely to reuse the
original source definitions. No output-subset choice enters the stored row
or the source function. The actual global-output decoder supplies exactly
the bank index needed by a query.
-/

namespace ThreeSum.BlockSourceOccurrenceOrder

open GlobalEncoding BlockEncoding BlockCoefficientRows OutputDecodeOrder
open OutputDecodeRecords OutputDecodeOccurrenceCode GlobalKeyEnumeration

def occurrences (h J k : ℕ) : Occurrences h J := fun j =>
  ⟨(indices (scheduleSize h) J k).getD j.val 0,indices_getD_lt (schedule_pos h) j.isLt⟩

def representative (h J k : ℕ) : GlobalOutput h J :=
  fun j => (occurrences h J k j,(blockDefault h).2)

@[simp] theorem outputOccurrences_representative (h J k : ℕ) :
    outputOccurrences (representative h J k) = occurrences h J k := rfl

theorem row_coordinate {h J k j : ℕ} (hj : j < J) :
    occurrenceIndices (outputOccurrences (representative h J k)) j =
      (indices (scheduleSize h) J k).getD j 0 := by
  rw [occurrenceIndices_fin _ ⟨j,hj⟩]
  rfl

theorem decoded_occurrences {h J k : ℕ} (hk : k < localCount h^J) :
    outputOccurrences (representative h J (code (scheduleSize h) (layerCount h) J k)) =
      outputOccurrences ((globalRecords h J).getD k (outputDefault h J)) := by
  funext j
  apply Fin.ext
  change (indices (scheduleSize h) J (code (scheduleSize h) (layerCount h) J k)).getD j.val 0 = _
  rw [source_code_coordinate h J k j.isLt]
  exact (original_occurrence_index hk j).symm

theorem leftSource_decoded {β : Type*} [Fintype β] [DecidableEq β]
    {h J k : ℕ} (P : ℤ) (B : Finset β) (b : β → ℤ) (hk : k < localCount h^J) :
    BlockIndexedQuery.leftSource P B b
      (representative h J (code (scheduleSize h) (layerCount h) J k)) =
    BlockIndexedQuery.leftSource P B b ((globalRecords h J).getD k (outputDefault h J)) :=
  BlockSourceSharing.leftSource_eq_of_occurrences P B b (decoded_occurrences hk)

theorem rightSource_decoded {β : Type*} [Fintype β] [DecidableEq β]
    {h J k : ℕ} (P d : ℤ) (B : Finset β) (b : β → ℤ) (hk : k < localCount h^J) :
    BlockIndexedQuery.rightSource P d B b
      (representative h J (code (scheduleSize h) (layerCount h) J k)) =
    BlockIndexedQuery.rightSource P d B b ((globalRecords h J).getD k (outputDefault h J)) :=
  BlockSourceSharing.rightSource_eq_of_occurrences P d B b (decoded_occurrences hk)

end ThreeSum.BlockSourceOccurrenceOrder
end

section
/-! unit: Submission.ThreeSum.LightBlockSourceCatalog (from Submission/Submission/ThreeSum/LightBlockSourceCatalog.lean) -/

/-!
# Constructed occurrence rows and their shared source banks

The first call constructs every big-endian occurrence row from its physical
bank index. The second call builds the two retained original source-stage
families once for that row. Original-band histograms and selected cover data
remain available throughout. No array of complete output records is read.
-/

namespace ThreeSum.LightBlockSourceCatalog

open Light BlockEncoding GlobalEncoding BlockIndex BlockCoefficientRows
open SubsetAddress LocalCoverBounds BlockSourceEncoding LightBlockSourceBatchLayout
open BlockSourceOccurrenceOrder OutputDecodeOrder OutputDecodeRecords

set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

def count (h J : ℕ) : ℕ := scheduleSize h^J

def body (pRows pBatch : ℕ) : Stmt :=
  (Stmt.seq (
  .call pRows [v 16,v 0,v 23,v 7,v 22] 24 ) (
  .call pBatch [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
    v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22] 24
))

def time (h J cut : ℕ) : ℕ :=
  LightSourceOccurrenceArray.time (count h J) J+
    LightBlockSourceBatch.time (count h J) h J cut+400

def space (base h J cut : ℕ) : ℕ :=
  max (LightBlockSourceRetainedHost.space (work base (count h J) (J*(512*h)) cut) h J)
    (LightOutputDecodeDigits.space (work base (count h J) (J*(512*h)) cut) (count h J))

def word (NL NR h J : ℕ) : ℕ :=
  max (LightBlockSourceRetainedHost.word NL NR h J)
    (LightOutputDecodeDigits.word (count h J) (scheduleSize h) J)

structure Procs (P : Program) (pMain : ℕ) where
  pRows : ℕ
  pDigits : ℕ
  pDivide : ℕ
  pBatch : ℕ
  rows : P[pRows]? = some (LightSourceOccurrenceArray.body pDigits)
  digits : P[pDigits]? = some (LightOutputDecodeDigits.body pDivide)
  divide : P[pDivide]? = some LightOutputDecodeDivide.body
  batch : LightBlockSourceBatch.Procs P pBatch
  main : P[pMain]? = some (body pRows pBatch)

def Stored {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (μ : ℕ → ℤ) (h J base cut : ℕ) (P shift : ℤ)
    (B : Finset β) (b : β → ℤ) (A : Finset γ) (a : γ → ℤ) : Prop :=
  ∀ i < count h J, LightBlockSourceBatch.BankAt μ base (count h J) cut i P shift B b A a
    (representative h J i)

theorem Stored.decoded {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    {μ : ℕ → ℤ} {h J base cut k : ℕ} {P shift : ℤ}
    {B : Finset β} {b : β → ℤ} {A : Finset γ} {a : γ → ℤ}
    (H : Stored μ h J base cut P shift B b A a) (hk : k < localCount h^J) :
    LightBlockSourceBatch.BankAt μ base (count h J) cut
      (OutputDecodeOccurrenceCode.code (scheduleSize h) (layerCount h) J k)
      P shift B b A a ((GlobalKeyEnumeration.globalRecords h J).getD k (outputDefault h J)) :=
  (H _ (OutputDecodeOccurrenceCode.source_code_lt h J k)).reuse (decoded_occurrences hk)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {h J cut p NL NR occ maps candidates histL histR sourceHistL sourceHistR base : ℕ}
    {shift : ℤ} (B : Finset β) (b : β → ℤ) (A : Finset γ) (a : γ → ℤ)
    (vL vR : ℕ → ℤ) (eL : Fin NL ≃ B) (eR : Fin NR ≃ A)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+12 ≤ lim.depth)
    (hcut : cut ≤ J*(512*h)) (hocc : occ+count h J*J ≤ base)
    (hmaps : maps+2*(512*h)*scheduleSize h ≤ occ)
    (hcandidates : candidates+scheduleSize h ≤ occ)
    (hleft : histL+LightLocalCoverSchedule.rows h*localPrime h ≤ occ)
    (hright : histR+LightLocalCoverSchedule.rows h*localPrime h ≤ occ)
    (hsourceHistL : sourceHistL+modulus h J ≤ occ)
    (hsourceHistR : sourceHistR+modulus h J ≤ occ)
    (hspace : space base h J cut ≤ lim.space)
    (hword : (word NL NR h J : ℤ) ≤ lim.word)
    (hinputL : ∀ j : Fin NL, vL j.val = b (eL j))
    (hinputR : ∀ j : Fin NR, vR j.val = a (eR j))
    (hhistReadL : ∀ r < modulus h J,
      μ (sourceHistL+r) = (LightBlockSourceRetainedStages.histogram p (modulus h J) 0 vL NL r : ℤ))
    (hhistReadR : ∀ r < modulus h J,
      μ (sourceHistR+r) = (LightBlockSourceRetainedStages.histogram p (modulus h J) shift vR NR r : ℤ))
    (hcover : BlockSourceCoverInput.Input μ h maps candidates histL histR) :
    Meets lim P pMain d
      [J,512*h,h,localPrime h,localBucketCap h,cut,modulus h J,occ,maps,candidates,
        histL,histR,sourceHistL,sourceHistR,base,downsetCap (J*(512*h)) cut,count h J,
        banks base (count h J),stride (J*(512*h)) cut,maskBase base (count h J) (J*(512*h)) cut,
        bitBase base (count h J) (J*(512*h)) cut,rowOut base (count h J) (J*(512*h)) cut,
        work base (count h J) (J*(512*h)) cut,scheduleSize h]
      μ (time h J cut) (fun _ ν =>
        Stored ν h J base cut (p : ℤ) shift B b A a ∧
        (∀ i < count h J, ∀ j < J,
          ν (occ+i*J+j)=((indices (scheduleSize h) J i).getD j 0 : ℤ)) ∧ Kept μ ν occ) := by
  have hs : LightBlockSourceRetainedHost.space (work base (count h J) (J*(512*h)) cut) h J ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hsd : LightOutputDecodeDigits.space (work base (count h J) (J*(512*h)) cut) (count h J) ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hws : (LightBlockSourceRetainedHost.word NL NR h J : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans hword
  have hwd : (LightOutputDecodeDigits.word (count h J) (scheduleSize h) J : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hword
  have hbase : base ≤ work base (count h J) (J*(512*h)) cut := by
    have hb := banks_le_work base (count h J) (J*(512*h)) cut
    unfold banks at hb
    omega
  have hrunRows := LightSourceOccurrenceArray.meets (d := d+1) (μ := μ)
    (N := count h J) (J := J) (m := scheduleSize h) (dst := occ)
    (work := work base (count h J) (J*(512*h)) cut)
    C.rows C.digits C.divide hw (by omega) (by exact schedule_pos h)
    (hocc.trans hbase) hsd hwd
  apply Meets.of_body C.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrunRows _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrunRows ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro r ν ⟨rows,kept⟩; try with_unfolding_none refine Ends.skip ?_))
  have hcover' := hcover.of_kept kept hmaps hcandidates hleft hright
  have hhistL' : ∀ r < modulus h J,
      ν (sourceHistL+r) = (LightBlockSourceRetainedStages.histogram p (modulus h J) 0 vL NL r : ℤ) := by
    intro r hr
    exact (kept _ (by omega)).trans (hhistReadL r hr)
  have hhistR' : ∀ r < modulus h J,
      ν (sourceHistR+r) = (LightBlockSourceRetainedStages.histogram p (modulus h J) shift vR NR r : ℤ) := by
    intro r hr
    exact (kept _ (by omega)).trans (hhistReadR r hr)
  have hrows : ∀ i < count h J, ∀ j < J,
      ν (occ+i*J+j)=(occurrenceIndices (outputOccurrences (representative h J i)) j : ℤ) := by
    intro i hi j hj
    rw [row_coordinate hj]
    exact rows i hi j hj
  have hrunBatch := C.batch.meets (d := d+1) (μ := ν) (cut := cut) (p := p) (shift := shift)
    (occ := occ) (maps := maps) (candidates := candidates) (histL := histL) (histR := histR)
    (sourceHistL := sourceHistL) (sourceHistR := sourceHistR) (base := base) (count := count h J)
    B b A a (representative h J) vL vR eL eR hw (by omega) hcut hocc
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hs hws hinputL hinputR hhistL' hhistR' hrows hcover'
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrunBatch _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrunBatch ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      on_goal -1 => (rintro s ν' ⟨stored,kept'⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨stored,?_,?_⟩
  · intro i hi j hj
    have hm := Nat.mul_le_mul_right J (show i+1 ≤ count h J by omega)
    exact (kept' _ (by nlinarith)).trans (rows i hi j hj)
  · intro a ha
    exact (kept' a (by omega)).trans (kept a ha)

end ThreeSum.LightBlockSourceCatalog
end

section
/-! unit: Submission.ThreeSum.LightBlockSourceRetainedProgram (from Submission/Submission/ThreeSum/LightBlockSourceRetainedProgram.lean) -/

/-!
# Literal efficient program for original source-stage construction

The 41 procedures construct all occurrence-dependent data and reuse the
original band histograms. The cost has no factor proportional to the number
of original input incidences or the dense global modulus in this inner loop.
-/

namespace ThreeSum.LightBlockSourceRetainedProgram

open Light LightPascal LightSubsetAddress LightBlockSourceRetainedHost
open LocalCoverBounds SubsetAddress BlockSourceEncoding LightBlockSourceBuild

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def program : Program :=
  [LightBlockSourceRetainedHost.body 1 5 22,
    LightDownsetEnumerationSetup.body 2 3,powTableBody,
    LightDownsetEnumeration.body 4,LightSubsetEnumeration.body 4,
    LightSourcePreparation.body 6 12,LightBlockSourceHashes.body 7 10,
    LightBlockCoefficients.body 8 9,powTableBody,LightScaleArray.body,
    LightMaskHashes.body 8 11,LightOneHot.body 11,
    LightSourceFlagArray.body 13,LightSourceMaskFlags.body 14 17,
    LightMaskBits.body 15 16,powTableBody,LightMaskErase.body 16,
    LightSourceTrim.body 18,LightSourceRowFlag.body 19 20 21,
    LightSourceRowScan.body,emodBody,LightSourceFlagTest.body,
    LightSourceRetainedStages.body 23 25,LightSourceGather.body 24,emodBody,
    LightZetaStages.body 26 27,LightDownsetSize.body 31 38,
    LightZetaPass.body 28 29,LightSubsetEnumerationSetup.body 36 40,
    LightZetaBatch.body 30,LightZetaCell.body 31 38 39 37,
    LightSubsetSetup.body 32 36 37,buildBody 33 34,fillBody,rowBody 35,
    LightArray.linearBody,powTableBody,rankBody 37,LightSubsetOffset.body,
    LightMaskErase.body 39,LightSubsetEnumeration.body 40]

def programProcs : LightBlockSourceRetainedHost.Procs program 0 :=
  ⟨1,2,3,4,5,22,rfl,rfl,rfl,rfl,
    ⟨6,12,⟨7,8,9,10,11,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨13,⟨14,15,16,17,rfl,rfl,rfl,⟨18,19,20,21,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,
    ⟨23,24,25,rfl,rfl,
      ⟨26,27,28,40,29,30,31,32,33,34,35,36,37,38,39,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl⟩,rfl⟩

theorem program_length : program.length = 41 := rfl

theorem time_bound {h J cut : ℕ} (hcut : cut ≤ J*(512*h)) :
    LightBlockSourceRetainedHost.time h J cut ≤
      1200*(J*(512*h)+1)^2*(downsetCap (J*(512*h)) cut+1)+
      300*(J+1)*(512*h+1)+600*(J*(512*h)+1)*(downsetCap (J*(512*h)) cut+1)+
      downsetCap (J*(512*h)) cut*(300*(J*(512*h)+1)^2+
        J*(150*(512*h)+464*(Nat.log 2 ((512*h)*localPrime h+1)+1)+250)+400)+
      314*downsetCap (J*(512*h)) cut*(Nat.log 2 (endpointBound h J+1)+1)+
      12000*(J*(512*h)+1)^4*(downsetCap (J*(512*h)) cut+1)+1122 := by
  have he := LightDownsetEnumerationSetup.time_bound hcut
  have hp := LightSourcePreparation.time_bound (downsetCap (J*(512*h)) cut) J (512*h) (localPrime h)
  have hs := LightSourceRetainedStages.time_bound (E := endpointBound h J) hcut
  unfold LightBlockSourceRetainedHost.time
  nlinarith

def factor (h J : ℕ) : ℕ :=
  1200*(J*(512*h)+1)^2+300*(J+1)*(512*h+1)+600*(J*(512*h)+1)+
  (300*(J*(512*h)+1)^2+J*(150*(512*h)+464*(Nat.log 2 ((512*h)*localPrime h+1)+1)+250)+400)+
  314*(Nat.log 2 (endpointBound h J+1)+1)+12000*(J*(512*h)+1)^4+1122

theorem time_le_factor {h J cut : ℕ} (hcut : cut ≤ J*(512*h)) :
    LightBlockSourceRetainedHost.time h J cut ≤ factor h J*(downsetCap (J*(512*h)) cut+1) := by
  have ht := time_bound hcut
  have hc := Nat.le_succ (downsetCap (J*(512*h)) cut)
  have hsetup : 300*(J+1)*(512*h+1) ≤
      300*(J+1)*(512*h+1)*(downsetCap (J*(512*h)) cut+1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have htrim := Nat.mul_le_mul_right
    (300*(J*(512*h)+1)^2+J*(150*(512*h)+464*(Nat.log 2 ((512*h)*localPrime h+1)+1)+250)+400) hc
  have hg := Nat.mul_le_mul_left (314*(Nat.log 2 (endpointBound h J+1)+1)) hc
  have hconst : 1122 ≤ 1122*(downsetCap (J*(512*h)) cut+1) := by omega
  unfold factor
  nlinarith

end ThreeSum.LightBlockSourceRetainedProgram
end

section
/-! unit: Submission.ThreeSum.LightBlockSourceBatchProgram (from Submission/Submission/ThreeSum/LightBlockSourceBatchProgram.lean) -/

/-!
# Closed actual source-bank catalog program

The existing 41-procedure library is retained unchanged. Two host procedures
are appended with their actual call indices, giving a fixed 43-procedure
program. The table contains no source-function oracle and no Q enumeration.
-/

namespace ThreeSum.LightBlockSourceBatchProgram

open Light SubsetAddress

set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

def program : Program := LightBlockSourceRetainedProgram.program ++
  [LightBlockSourceBatchStep.body 0,LightBlockSourceBatch.body 41]

/-- The original procedure indices are unchanged by appending the hosts. -/
def sourceProcs : LightBlockSourceRetainedHost.Procs program 0 :=
  ⟨1,2,3,4,5,22,rfl,rfl,rfl,rfl,
    ⟨6,12,⟨7,8,9,10,11,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨13,⟨14,15,16,17,rfl,rfl,rfl,⟨18,19,20,21,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,
    ⟨23,24,25,rfl,rfl,
      ⟨26,27,28,40,29,30,31,32,33,34,35,36,37,38,39,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl⟩,rfl⟩

def programProcs : LightBlockSourceBatch.Procs program 42 :=
  ⟨41,⟨0,sourceProcs,rfl⟩,rfl⟩

theorem program_length : program.length=43 := rfl

theorem time_bound {count h J cut : ℕ} (hcut : cut ≤ J*(512*h)) :
    LightBlockSourceBatch.time count h J cut ≤
      (count+1)*(LightBlockSourceRetainedProgram.factor h J+720)*(downsetCap (J*(512*h)) cut+1) := by
  have ht := LightBlockSourceRetainedProgram.time_le_factor hcut
  have hc : 1 ≤ downsetCap (J*(512*h)) cut+1 := by omega
  have hb : LightBlockSourceRetainedHost.time h J cut+700 ≤
      (LightBlockSourceRetainedProgram.factor h J+700)*(downsetCap (J*(512*h)) cut+1) := by
    have hm := Nat.mul_le_mul_left 700 hc
    nlinarith
  have h20 : 20 ≤ (LightBlockSourceRetainedProgram.factor h J+720)*
      (downsetCap (J*(512*h)) cut+1) := by
    have hm := Nat.mul_le_mul_left (LightBlockSourceRetainedProgram.factor h J+720) hc
    omega
  unfold LightBlockSourceBatch.time LightBlockSourceBatchStep.time
  calc
    _ ≤ count*((LightBlockSourceRetainedProgram.factor h J+700)*
        (downsetCap (J*(512*h)) cut+1))+20 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left count (by simpa only [Nat.add_assoc] using hb)) 20
    _ ≤ count*((LightBlockSourceRetainedProgram.factor h J+720)*
        (downsetCap (J*(512*h)) cut+1))+
        (LightBlockSourceRetainedProgram.factor h J+720)*(downsetCap (J*(512*h)) cut+1) :=
      Nat.add_le_add (Nat.mul_le_mul_left count (Nat.mul_le_mul_right _ (by omega))) h20
    _ = _ := by ring

end ThreeSum.LightBlockSourceBatchProgram
end

section
/-! unit: Submission.ThreeSum.LightBlockSourceCatalogProgram (from Submission/Submission/ThreeSum/LightBlockSourceCatalogProgram.lean) -/

/-! # Literal program and finite cost of the constructed source catalog -/

namespace ThreeSum.LightBlockSourceCatalogProgram

open Light SubsetAddress LightBlockSourceCatalog

set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

def program : Program := LightBlockSourceBatchProgram.program ++
  [LightSourceOccurrenceArray.body 44,LightOutputDecodeDigits.body 45,
    LightOutputDecodeDivide.body,LightBlockSourceCatalog.body 43 42]

def sourceProcs : LightBlockSourceRetainedHost.Procs program 0 :=
  ⟨1,2,3,4,5,22,rfl,rfl,rfl,rfl,
    ⟨6,12,⟨7,8,9,10,11,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨13,⟨14,15,16,17,rfl,rfl,rfl,⟨18,19,20,21,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,
    ⟨23,24,25,rfl,rfl,
      ⟨26,27,28,40,29,30,31,32,33,34,35,36,37,38,39,
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl⟩,rfl⟩

def programProcs : LightBlockSourceCatalog.Procs program 46 :=
  ⟨43,44,45,42,rfl,rfl,rfl,⟨41,⟨0,sourceProcs,rfl⟩,rfl⟩,rfl⟩

theorem program_length : program.length = 47 := rfl

def factor (h J : ℕ) : ℕ :=
  LightBlockSourceRetainedProgram.factor h J+1120+
    300*(J+1)*(Nat.log 2 (count h J+1)+2)

theorem time_bound {h J cut : ℕ} (hcut : cut ≤ J*(512*h)) :
    LightBlockSourceCatalog.time h J cut ≤
      (count h J+1)*factor h J*(downsetCap (J*(512*h)) cut+1) := by
  have hb := LightBlockSourceBatchProgram.time_bound (count := count h J) hcut
  have hr := LightSourceOccurrenceArray.time_bound (count h J) J
  have hr' : LightSourceOccurrenceArray.time (count h J) J ≤
      (count h J+1)*(300*(J+1)*(Nat.log 2 (count h J+1)+2))*
        (downsetCap (J*(512*h)) cut+1) := by
    calc
      _ ≤ (count h J+1)*(300*(J+1)*(Nat.log 2 (count h J+1)+2)) := by
        simpa only [mul_assoc,mul_comm,mul_left_comm] using hr
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have hconst : 400 ≤ (count h J+1)*400*(downsetCap (J*(512*h)) cut+1) := by
    calc
      _ ≤ (count h J+1)*400 := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  unfold LightBlockSourceCatalog.time
  calc
    _ ≤ (count h J+1)*(300*(J+1)*(Nat.log 2 (count h J+1)+2))*
          (downsetCap (J*(512*h)) cut+1)+
        (count h J+1)*(LightBlockSourceRetainedProgram.factor h J+720)*
          (downsetCap (J*(512*h)) cut+1)+
        (count h J+1)*400*(downsetCap (J*(512*h)) cut+1) :=
      Nat.add_le_add (Nat.add_le_add hr' hb) hconst
    _ = _ := by unfold factor; ring

end ThreeSum.LightBlockSourceCatalogProgram
end

section
/-! unit: Submission.ThreeSum.BlockSourceStageCosts (from Submission/Submission/ThreeSum/BlockSourceStageCosts.lean) -/

/-!
# Charge of the actual shared-histogram source host to the encoder ledger

For each band index and occurrence vector the literal host constructs both
source families. The actual source-band and occurrence iterator is still
an outer composition obligation; this bound charges its body with the
existing exact finite counts and introduces no output-subset factor.
-/

namespace ThreeSum.BlockSourceStageCosts

open Scales TrimScales StageBounds CostLedger BlockSourceSharing

def work (n : ℕ) : ℕ :=
  bandCount n*scheduleCount n*LightBlockSourceRetainedHost.time
    (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n)

theorem work_le_encoderCount (n : ℕ) :
    work n ≤ LightBlockSourceRetainedProgram.factor
      (microHalf (inputBits n)) (blockCount (inputBits n))*(256*mu n+2)*encoderCount n := by
  have hcut : mu n ≤ blockCount (inputBits n)*(512*microHalf (inputBits n)) := by
    rw [width_eq]
    omega
  have ht := LightBlockSourceRetainedProgram.time_le_factor hcut
  rw [width_eq] at ht
  have hd := downset_add_one_le_fullOutputs n
  have he : bandCount n*scheduleCount n*fullOutputs n ≤ encoderCount n := by
    calc
      _ ≤ 2*(bandCount n*scheduleCount n*fullOutputs n) :=
        Nat.le_mul_of_pos_left _ (by omega)
      _ = encoderCount n := by unfold encoderCount; ring
  unfold work
  calc
    _ ≤ bandCount n*scheduleCount n*
        (LightBlockSourceRetainedProgram.factor (microHalf (inputBits n))
          (blockCount (inputBits n))*((256*mu n+2)*fullOutputs n)) :=
      Nat.mul_le_mul_left _ (ht.trans (Nat.mul_le_mul_left _ hd))
    _ = LightBlockSourceRetainedProgram.factor (microHalf (inputBits n))
        (blockCount (inputBits n))*(256*mu n+2)*(bandCount n*scheduleCount n*fullOutputs n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ he

end ThreeSum.BlockSourceStageCosts
end

section
/-! unit: Submission.ThreeSum.BlockSourceCatalogCosts (from Submission/Submission/ThreeSum/BlockSourceCatalogCosts.lean) -/

/-!
# Exact shared-bank dimensions and charge of the actual catalog

There are two stage families for each original band and occurrence vector.
The decoder and bank-loop overhead are included. Neither the number of
complete output subsets nor the three-valued query lift multiplies this
construction.
-/

namespace ThreeSum.BlockSourceCatalogCosts

open Scales TrimScales StageBounds CostLedger BlockSourceSharing SubsetAddress
open LightBlockSourceBatchLayout

theorem count_eq_scheduleCount (n : ℕ) :
    LightBlockSourceCatalog.count (microHalf (inputBits n)) (blockCount (inputBits n)) =
      scheduleCount n := by
  unfold LightBlockSourceCatalog.count
  rw [← occurrence_card,occurrence_card_eq_scheduleCount]

theorem work_address (base count W cut : ℕ) :
    LightBlockSourceBatchLayout.work base count W cut =
      base+count*(stride W cut+2)+downsetCap W cut+W+2 := by
  unfold LightBlockSourceBatchLayout.work rowOut bitBase maskBase slot banks
  ring

theorem stride_add_two_le (W cut : ℕ) :
    stride W cut+2 ≤ (2*W+7)*(downsetCap W cut+1) := by
  unfold stride family
  nlinarith

/-- The number of retained stage families, before counting their cells. -/
def stageFamilyCount (n : ℕ) : ℕ :=
  2*bandCount n*LightBlockSourceCatalog.count (microHalf (inputBits n)) (blockCount (inputBits n))

theorem stageFamilyCount_eq (n : ℕ) : stageFamilyCount n = 2*bandCount n*scheduleCount n := by
  unfold stageFamilyCount
  rw [count_eq_scheduleCount]

/-- Every family has one compact table for each suffix stage. -/
def stageCellCount (n : ℕ) : ℕ :=
  stageFamilyCount n*family (256*mu n) (mu n)

theorem stageCellCount_eq (n : ℕ) :
    stageCellCount n = 2*bandCount n*scheduleCount n*(256*mu n+1)*
      downsetCap (256*mu n) (mu n) := by
  unfold stageCellCount family
  rw [stageFamilyCount_eq]
  ring

theorem stageCellCount_le_encoderCount (n : ℕ) :
    stageCellCount n ≤ (256*mu n+1)*(mu n+1)*encoderCount n := by
  rw [stageCellCount_eq]
  calc
    _ ≤ 2*bandCount n*scheduleCount n*(256*mu n+1)*((mu n+1)*fullOutputs n) :=
      Nat.mul_le_mul_left _ (downset_le_fullOutputs n)
    _ = _ := by unfold encoderCount; ring

def work (n : ℕ) : ℕ := bandCount n*LightBlockSourceCatalog.time
  (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n)

theorem work_le_encoderCount (n : ℕ) :
    work n ≤ LightBlockSourceCatalogProgram.factor
      (microHalf (inputBits n)) (blockCount (inputBits n))*(256*mu n+2)*encoderCount n := by
  have hcut : mu n ≤ blockCount (inputBits n)*(512*microHalf (inputBits n)) := by
    rw [width_eq]
    omega
  have ht := LightBlockSourceCatalogProgram.time_bound hcut
  rw [width_eq] at ht
  have hcpos : 0 < LightBlockSourceCatalog.count (microHalf (inputBits n)) (blockCount (inputBits n)) :=
    pow_pos (OutputDecodeRecords.schedule_pos (microHalf (inputBits n))) _
  have hc : LightBlockSourceCatalog.count (microHalf (inputBits n)) (blockCount (inputBits n))+1 ≤
      2*LightBlockSourceCatalog.count (microHalf (inputBits n)) (blockCount (inputBits n)) := by omega
  have hd := downset_add_one_le_fullOutputs n
  unfold work
  calc
    _ ≤ bandCount n*((LightBlockSourceCatalog.count (microHalf (inputBits n)) (blockCount (inputBits n))+1)*
        LightBlockSourceCatalogProgram.factor (microHalf (inputBits n)) (blockCount (inputBits n))*
        (downsetCap (256*mu n) (mu n)+1)) := Nat.mul_le_mul_left _ ht
    _ ≤ bandCount n*((2*LightBlockSourceCatalog.count (microHalf (inputBits n)) (blockCount (inputBits n)))*
        LightBlockSourceCatalogProgram.factor (microHalf (inputBits n)) (blockCount (inputBits n))*
        ((256*mu n+2)*fullOutputs n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) hd)
    _ = _ := by rw [count_eq_scheduleCount]; unfold encoderCount; ring

/-- Occurrence rows and persistent bank records, excluding reusable scratch. -/
def catalogCells (n : ℕ) : ℕ :=
  bandCount n*scheduleCount n*(blockCount (inputBits n)+stride (256*mu n) (mu n)+2)

theorem catalogCells_le_encoderCount (n : ℕ) :
    catalogCells n ≤ (blockCount (inputBits n)+2*(256*mu n)+7)*(256*mu n+2)*encoderCount n := by
  have hstride := stride_add_two_le (256*mu n) (mu n)
  have hJ : blockCount (inputBits n) ≤
      blockCount (inputBits n)*(downsetCap (256*mu n) (mu n)+1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hslot : blockCount (inputBits n)+stride (256*mu n) (mu n)+2 ≤
      (blockCount (inputBits n)+2*(256*mu n)+7)*(downsetCap (256*mu n) (mu n)+1) := by
    nlinarith
  have hd := downset_add_one_le_fullOutputs n
  have he : bandCount n*scheduleCount n*fullOutputs n ≤ encoderCount n := by
    calc
      _ ≤ 2*(bandCount n*scheduleCount n*fullOutputs n) :=
        Nat.le_mul_of_pos_left _ (by omega)
      _ = encoderCount n := by unfold encoderCount; ring
  unfold catalogCells
  calc
    _ ≤ bandCount n*scheduleCount n*((blockCount (inputBits n)+2*(256*mu n)+7)*
        ((256*mu n+2)*fullOutputs n)) :=
      Nat.mul_le_mul_left _ (hslot.trans (Nat.mul_le_mul_left _ hd))
    _ = (blockCount (inputBits n)+2*(256*mu n)+7)*(256*mu n+2)*
        (bandCount n*scheduleCount n*fullOutputs n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ he

end ThreeSum.BlockSourceCatalogCosts
end

section
/-! unit: Submission.ThreeSum.Coloring (from Submission/Submission/ThreeSum/Coloring.lean) -/

/-!
# A finite, deterministic three-color reduction

The family below enumerates two positions of the binary representation of an
array index and all 81 maps from their four patterns to three colors.  Its
parameter count is exactly `81 * d^2`.  In particular it never enumerates all
three-colorings of the input.  The final equivalence allows repeated input
values and deduplicates each color class into a finite set.
-/

namespace ThreeSum.Coloring

variable {α : Type*}

private theorem exists_coordinate_ne {s t : α → Bool} (h : s ≠ t) :
    ∃ i, s i ≠ t i := by
  classical
  by_contra hn
  push Not at hn
  exact h (funext hn)

/-- Two coordinates suffice to distinguish any three different binary words. -/
theorem two_coordinates_separate {s t u : α → Bool}
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    ∃ i j, (s i, s j) ≠ (t i, t j) ∧
      (s i, s j) ≠ (u i, u j) ∧ (t i, t j) ≠ (u i, u j) := by
  obtain ⟨i, hi⟩ := exists_coordinate_ne hst
  have hui : u i = s i ∨ u i = t i := by
    cases hs : s i <;> cases ht : t i <;> cases hu : u i <;> simp_all
  rcases hui with hui | hui
  · obtain ⟨j, hj⟩ := exists_coordinate_ne hsu
    refine ⟨i, j, ?_, ?_, ?_⟩
    · exact fun he => hi (congrArg Prod.fst he)
    · exact fun he => hj (congrArg Prod.snd he)
    · intro he
      exact hi ((congrArg Prod.fst he).trans hui).symm
  · obtain ⟨j, hj⟩ := exists_coordinate_ne htu
    refine ⟨i, j, ?_, ?_, ?_⟩
    · exact fun he => hi (congrArg Prod.fst he)
    · intro he
      exact hi ((congrArg Prod.fst he).trans hui)
    · exact fun he => hj (congrArg Prod.snd he)

/-- An explicitly enumerable parameter space: two coordinates and an 81-entry
choice of a color map. -/
abbrev Parameter (d : ℕ) := (Fin d × Fin d) × ((Bool × Bool) → Fin 3)

def applyColor {d : ℕ} (p : Parameter d) (word : Fin d → Bool) : Fin 3 :=
  p.2 (word p.1.1, word p.1.2)

theorem parameter_card (d : ℕ) : Fintype.card (Parameter d) = 81 * d ^ 2 := by
  simp [Parameter, Fintype.card_fun, pow_two, Nat.mul_comm, Nat.mul_left_comm,
    Nat.mul_assoc]

/-- Enumeration of the small parameter space separates the words in the
specified order, so no permutation of the three-set equation is needed. -/
theorem exists_separating_parameter {d : ℕ} {s t u : Fin d → Bool}
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    ∃ p : Parameter d, applyColor p s = 0 ∧ applyColor p t = 1 ∧
      applyColor p u = 2 := by
  obtain ⟨i, j, hst', hsu', htu'⟩ := two_coordinates_separate hst hsu htu
  let f : (Bool × Bool) → Fin 3 := fun x =>
    if x = (s i, s j) then 0 else if x = (t i, t j) then 1 else 2
  refine ⟨((i, j), f), ?_, ?_, ?_⟩
  · simp [applyColor, f]
  · simp [applyColor, f, Ne.symm hst']
  · simp [applyColor, f, Ne.symm hsu', Ne.symm htu']

/-- The minimum binary width needed for indices from zero through `n-1`. -/
def indexWidth (n : ℕ) : ℕ := Nat.size (n - 1)

def indexWord {n : ℕ} (i : Fin n) : Fin (indexWidth n) → Bool :=
  fun j => i.val.testBit j.val

theorem index_lt_pow_width {n : ℕ} (i : Fin n) : i.val < 2 ^ indexWidth n := by
  exact (show i.val ≤ n - 1 by omega).trans_lt (Nat.lt_size_self (n - 1))

theorem indexWord_injective (n : ℕ) : Function.Injective (@indexWord n) := by
  intro i j hij
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < indexWidth n
  · exact congrFun hij ⟨k, hk⟩
  · have hp : 2 ^ indexWidth n ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((index_lt_pow_width i).trans_le hp),
      Nat.testBit_eq_false_of_lt ((index_lt_pow_width j).trans_le hp)]

/-- The width is bounded by any binary length that can hold all `n` indices. -/
theorem indexWidth_le {n d : ℕ} (hn : n ≤ 2 ^ d) : indexWidth n ≤ d := by
  by_cases hzero : n = 0
  · simp [indexWidth, hzero]
  · exact Nat.size_le.mpr (by omega)

theorem indexWidth_le_log2 (n : ℕ) : indexWidth n ≤ n.log2 + 1 :=
  indexWidth_le Nat.lt_log2_self.le

def colorIndex {n : ℕ} (p : Parameter (indexWidth n)) (i : Fin n) : Fin 3 :=
  applyColor p (indexWord i)

/-- The actual family is an image of the small, explicitly enumerable
parameter domain. Duplicate colorings can be discarded. -/
def family (n : ℕ) : Finset (Fin n → Fin 3) :=
  Finset.univ.image (fun p : Parameter (indexWidth n) => colorIndex p)

theorem family_card_bound (n : ℕ) :
    (family n).card ≤ 81 * (indexWidth n) ^ 2 := by
  calc
    (family n).card ≤ Fintype.card (Parameter (indexWidth n)) :=
      Finset.card_image_le
    _ = _ := parameter_card _

/-- An exact logarithmic bound, valid also for input sizes zero and one. -/
theorem parameter_card_log_bound (n : ℕ) :
    Fintype.card (Parameter (indexWidth n)) ≤ 81 * (n.log2 + 1) ^ 2 := by
  rw [parameter_card]
  exact Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left (indexWidth_le_log2 n) 2)

theorem family_card_log_bound (n : ℕ) :
    (family n).card ≤ 81 * (n.log2 + 1) ^ 2 := by
  exact (family_card_bound n).trans
    (Nat.mul_le_mul_left 81 (Nat.pow_le_pow_left (indexWidth_le_log2 n) 2))

theorem family_separates {n : ℕ} {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ∃ c ∈ family n, c i = 0 ∧ c j = 1 ∧ c k = 2 := by
  obtain ⟨p, hp⟩ := exists_separating_parameter
    (fun h => hij (indexWord_injective n h)) (fun h => hik (indexWord_injective n h))
    (fun h => hjk (indexWord_injective n h))
  exact ⟨colorIndex p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩, hp⟩

/-- Values are deduplicated inside each class, retaining original index
witnesses through image membership. -/
def values {n : ℕ} (x : Fin n → ℤ) (c : Fin n → Fin 3) (color : Fin 3) :
    Finset ℤ :=
  (Finset.univ.filter (fun i => c i = color)).image x

def negValues {n : ℕ} (x : Fin n → ℤ) (c : Fin n → Fin 3) : Finset ℤ :=
  (values x c 2).image (fun z => -z)

theorem mem_values {n : ℕ} (x : Fin n → ℤ) (c : Fin n → Fin 3)
    (color : Fin 3) (v : ℤ) :
    v ∈ values x c color ↔ ∃ i, c i = color ∧ x i = v := by
  simp [values]

theorem mem_negValues {n : ℕ} (x : Fin n → ℤ) (c : Fin n → Fin 3) (v : ℤ) :
    v ∈ negValues x c ↔ ∃ i, c i = 2 ∧ -x i = v := by
  simp [negValues, mem_values]

def DistinctZeroSum {n : ℕ} (x : Fin n → ℤ) : Prop :=
  ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ x i + x j + x k = 0

def ThreeSetWitness (a b c : Finset ℤ) : Prop :=
  ∃ u ∈ a, ∃ v ∈ b, ∃ w ∈ c, u + v = w

/-- Exact equivalence between an array 3SUM witness at distinct positions and
one of the enumerated, deduplicated three-set instances. -/
theorem reduction_correct {n : ℕ} (x : Fin n → ℤ) :
    DistinctZeroSum x ↔ ∃ c ∈ family n,
      ThreeSetWitness (values x c 0) (values x c 1) (negValues x c) := by
  constructor
  · rintro ⟨i, j, k, hij, hik, hjk, hsum⟩
    obtain ⟨c, hc, hi, hj, hk⟩ := family_separates hij hik hjk
    refine ⟨c, hc, x i, (mem_values x c 0 _).mpr ⟨i, hi, rfl⟩,
      x j, (mem_values x c 1 _).mpr ⟨j, hj, rfl⟩,
      -x k, (mem_negValues x c _).mpr ⟨k, hk, rfl⟩, ?_⟩
    omega
  · rintro ⟨c, _, a, ha, b, hb, z, hz, he⟩
    obtain ⟨i, hi, rfl⟩ := (mem_values x c 0 a).mp ha
    obtain ⟨j, hj, rfl⟩ := (mem_values x c 1 b).mp hb
    obtain ⟨k, hk, rfl⟩ := (mem_negValues x c z).mp hz
    refine ⟨i, j, k, ?_, ?_, ?_, by omega⟩
    · intro heq
      subst j
      simp_all
    · intro heq
      subst k
      simp_all
    · intro heq
      subst k
      simp_all

/-- The executable reduction calls its supplied three-set solver over the
small parameter domain directly. It does not materialize all colorings. -/
def runReduction {n : ℕ} (x : Fin n → ℤ)
    (solve : Finset ℤ → Finset ℤ → Finset ℤ → Bool) : Bool :=
  decide (∃ p : Parameter (indexWidth n),
    solve (values x (colorIndex p) 0) (values x (colorIndex p) 1)
      (negValues x (colorIndex p)) = true)

/-- Correctness composes with a supplied exact three-set solver. The solver's
running time is deliberately not claimed by this reduction theorem. -/
theorem runReduction_correct {n : ℕ} (x : Fin n → ℤ)
    (solve : Finset ℤ → Finset ℤ → Finset ℤ → Bool)
    (hsolve : ∀ a b c, solve a b c = true ↔ ThreeSetWitness a b c) :
    runReduction x solve = true ↔ DistinctZeroSum x := by
  rw [reduction_correct]
  simp only [runReduction, decide_eq_true_eq, hsolve]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨colorIndex p, Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩, hp⟩
  · rintro ⟨c, hc, hp⟩
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨p, hp⟩

end ThreeSum.Coloring
end

section
/-! unit: Submission.ThreeSum.BruteTripleIndex (from Submission/Submission/ThreeSum/BruteTripleIndex.lean) -/

/-! # A literal order of all original-position triples for the finite fallback -/

namespace ThreeSum.BruteTripleIndex

def first (n t : ℕ) : ℕ := t/n/n
def second (n t : ℕ) : ℕ := t/n%n
def third (n t : ℕ) : ℕ := t%n

theorem bounds {n t : ℕ} (hn : 0 < n) (ht : t < n^3) :
    first n t < n ∧ second n t < n ∧ third n t < n := by
  have ht' : t < (n*n)*n := by simpa only [pow_succ,pow_zero,one_mul] using ht
  have hq : t/n < n*n := (Nat.div_lt_iff_lt_mul hn).mpr ht'
  exact ⟨(Nat.div_lt_iff_lt_mul hn).mpr hq,Nat.mod_lt _ hn,Nat.mod_lt _ hn⟩

def code {n : ℕ} (i j k : Fin n) : ℕ := (i.val*n+j.val)*n+k.val

theorem code_lt {n : ℕ} (i j k : Fin n) : code i j k < n^3 := by
  have hpair : i.val*n+j.val < n*n := by
    calc
      _ < i.val*n+n := Nat.add_lt_add_left j.isLt _
      _ = (i.val+1)*n := by ring
      _ ≤ n*n := Nat.mul_le_mul_right n (by omega)
  calc
    code i j k < (i.val*n+j.val)*n+n := Nat.add_lt_add_left k.isLt _
    _ = (i.val*n+j.val+1)*n := by ring
    _ ≤ (n*n)*n := Nat.mul_le_mul_right n (by omega)
    _ = n^3 := by ring

theorem decode_code {n : ℕ} (i j k : Fin n) :
    first n (code i j k)=i.val ∧ second n (code i j k)=j.val ∧ third n (code i j k)=k.val := by
  have hn : 0 < n := by have := i.isLt; omega
  have hq : code i j k/n=i.val*n+j.val := by
    unfold code
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt k.isLt]
    simp
  have hi : (i.val*n+j.val)/n=i.val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt j.isLt]
    simp
  have hj : (i.val*n+j.val)%n=j.val := by
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt j.isLt]
  have hk : code i j k%n=k.val := by
    unfold code
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt k.isLt]
  exact ⟨by simp only [first,hq,hi],by simp only [second,hq,hj],hk⟩

def witness {n t : ℕ} (x : Fin n → ℤ) (hn : 0 < n) (ht : t < n^3) : Prop :=
  let a : Fin n := ⟨first n t,(bounds hn ht).1⟩
  let b : Fin n := ⟨second n t,(bounds hn ht).2.1⟩
  let c : Fin n := ⟨third n t,(bounds hn ht).2.2⟩
  a≠b ∧ a≠c ∧ b≠c ∧ x a+x b+x c=0

def Hit {n : ℕ} (x : Fin n → ℤ) (hn : 0 < n) (t : ℕ) : Prop :=
  ∃ i, ∃ hi : i < n^3, i < t ∧ witness x hn hi

theorem hit_zero {n : ℕ} (x : Fin n → ℤ) (hn : 0 < n) : ¬ Hit x hn 0 := by
  rintro ⟨_,_,hlt,_⟩
  omega

theorem hit_succ {n t : ℕ} (x : Fin n → ℤ) (hn : 0 < n) (ht : t < n^3) :
    Hit x hn (t+1) ↔ Hit x hn t ∨ witness x hn ht := by
  constructor
  · rintro ⟨i,hi,hlt,hx⟩
    by_cases he : i=t
    · subst i
      exact Or.inr hx
    · exact Or.inl ⟨i,hi,by omega,hx⟩
  · rintro (⟨i,hi,hlt,hx⟩ | hx)
    · exact ⟨i,hi,by omega,hx⟩
    · exact ⟨t,ht,by omega,hx⟩

theorem hit_complete {n : ℕ} (x : Fin n → ℤ) (hn : 0 < n) :
    Hit x hn (n^3) ↔ Coloring.DistinctZeroSum x := by
  constructor
  · rintro ⟨i,hi,_,hx⟩
    exact ⟨⟨first n i,(bounds hn hi).1⟩,⟨second n i,(bounds hn hi).2.1⟩,
      ⟨third n i,(bounds hn hi).2.2⟩,hx⟩
  · rintro ⟨i,j,k,hij,hik,hjk,hzero⟩
    refine ⟨code i j k,code_lt i j k,code_lt i j k,?_⟩
    have ha : (⟨first n (code i j k),(bounds hn (code_lt i j k)).1⟩ : Fin n)=i :=
      Fin.ext (decode_code i j k).1
    have hb : (⟨second n (code i j k),(bounds hn (code_lt i j k)).2.1⟩ : Fin n)=j :=
      Fin.ext (decode_code i j k).2.1
    have hc : (⟨third n (code i j k),(bounds hn (code_lt i j k)).2.2⟩ : Fin n)=k :=
      Fin.ext (decode_code i j k).2.2
    simpa only [witness,ha,hb,hc] using And.intro hij (And.intro hik (And.intro hjk hzero))

end ThreeSum.BruteTripleIndex
end

section
/-! unit: Submission.ThreeSum.ColorBandBounds (from Submission/Submission/ThreeSum/ColorBandBounds.lean) -/

/-! # Uniform band resources for three classes whose lengths sum to n -/

namespace ThreeSum.ColorBandBounds

open BandPartition

set_option maxRecDepth 4000
set_option maxHeartbeats 800000

def count (n g : ℕ) : ℕ := 3*(size n g)^2
def width (n g : ℕ) : ℕ := LightBandEnumeration.width (size n g) (size n g) (size n g)
def time (n g : ℕ) : ℕ :=
  2100*(n+1)*(Nat.clog 2 n+1)+1000*(count n g+n+1)*(width n g+1)+400
def space (work n g : ℕ) : ℕ := work+n+count n g+width n g+1
def word (n g U : ℕ) : ℕ := n+g+2+
  LightBandEnumeration.word (size n g) (size n g) (size n g) U
def depth (n g : ℕ) : ℕ := n+Nat.clog 2 n+width n g+10

theorem count_le {a b c n g : ℕ} (hlen : a+b+c=n) :
    LightBandEnumeration.count (size a g) (size b g) (size c g) ≤ count n g := by
  simpa only [count,hlen] using LightBandPreprocessing.count_square_bound a b c g

theorem width_le {a b c n g : ℕ} (hlen : a+b+c=n) :
    LightBandEnumeration.width (size a g) (size b g) (size c g) ≤ width n g :=
  LightBandEnumeration.width_mono (size_mono (by omega : a ≤ n))
    (size_mono (by omega : b ≤ n)) (size_mono (by omega : c ≤ n))

theorem time_le {a b c n g : ℕ} (hlen : a+b+c=n) :
    LightBandPreprocessing.time a b c g ≤ time n g := by
  have ht := LightBandPreprocessing.time_bound a b c g
  have hc := count_le (g := g) hlen
  have hw := width_le (g := g) hlen
  have hp := Nat.mul_le_mul (Nat.mul_le_mul_left 1000
    (show LightBandEnumeration.count (size a g) (size b g) (size c g)+a+b+c+1 ≤
      count n g+n+1 by omega)) (Nat.add_le_add_right hw 1)
  unfold time
  rw [hlen] at ht
  omega

theorem space_le {a b c n g work : ℕ} (hlen : a+b+c=n) :
    LightBandPreprocessing.space work a b c g ≤ space work n g := by
  have hc := count_le (g := g) hlen
  have hw := width_le (g := g) hlen
  unfold LightBandPreprocessing.space space
  omega

theorem word_le {a b c n g U : ℕ} (hlen : a+b+c=n) :
    LightBandPreprocessing.word a b c g U ≤ word n g U := by
  have ha := size_mono (g := g) (by omega : a ≤ n)
  have hb := size_mono (g := g) (by omega : b ≤ n)
  have hc := size_mono (g := g) (by omega : c ≤ n)
  unfold LightBandPreprocessing.word word LightBandEnumeration.word
  omega

theorem depth_le {a b c n g : ℕ} (hlen : a+b+c=n) :
    LightBandPreprocessing.depth a b c g ≤ depth n g := by
  have hw := width_le (g := g) hlen
  unfold LightBandPreprocessing.depth depth
  rw [hlen]
  omega

end ThreeSum.ColorBandBounds
end

section
/-! unit: Submission.ThreeSum.LightClassFilter (from Submission/Submission/ThreeSum/LightClassFilter.lean) -/

/-!
# Stable extraction of one color class from the original signed array

The program reads stored colors and original values. It writes a length
header followed by exactly the selected values, optionally negated. Repeated
values are preserved; deduplication belongs to the later normalization pass.
-/

namespace ThreeSum.LightClassFilter

open Light

set_option maxHeartbeats 1200000

def items (x : ℕ → ℤ) (color : ℕ → ℕ) (want : ℕ) (scale : ℤ) (n : ℕ) : List ℤ :=
  ((List.range n).filter fun i => decide (color i = want)).map fun i => scale*x i

@[simp] theorem items_zero (x : ℕ → ℤ) (color : ℕ → ℕ) (want : ℕ) (scale : ℤ) :
    items x color want scale 0 = [] := by simp [items]

theorem items_succ (x : ℕ → ℤ) (color : ℕ → ℕ) (want : ℕ) (scale : ℤ) (n : ℕ) :
    items x color want scale (n+1) =
      items x color want scale n ++ (if color n = want then [scale*x n] else []) := by
  by_cases h : color n = want <;> simp [items,List.range_succ,h]

theorem items_length_le (x : ℕ → ℤ) (color : ℕ → ℕ) (want : ℕ) (scale : ℤ) (n : ℕ) :
    (items x color want scale n).length ≤ n := by
  simpa only [items,List.length_map,List.length_range] using
    List.length_filter_le (p := fun i => decide (color i = want)) (l := List.range n)

theorem mem_items (x : ℕ → ℤ) (color : ℕ → ℕ) (want : ℕ) (scale : ℤ) (n : ℕ) (z : ℤ) :
    z ∈ items x color want scale n ↔ ∃ i, i < n ∧ color i = want ∧ scale*x i = z := by
  simp [items,and_assoc]

def roundBody : Stmt :=
  .ite ((Cond.eq (M ((Expr.op Op.add (v 1 ) ( v 7))) ) ( v 4)))
    ((Stmt.seq (.store ((Expr.op Op.add (Expr.op Op.add (v 2 ) ( k 1 )) ( v 6))) ((Expr.op Op.mul (v 5 ) ( M ((Expr.op Op.add (v 0 ) ( v 7)))))) ) (
      .set 6 ((Expr.op Op.add (v 6 ) ( k 1)))))) .skip

/-- Source, color array, output header, input length, desired color, sign. -/
def body : Stmt :=
  (Stmt.seq (
  .set 6 (k 0) ) (Stmt.seq (
  .for 7 (v 3) roundBody ) (Stmt.seq (
  .store (v 2) (v 6) ) (
  .set 0 (v 6)
))))

def time (n : ℕ) : ℕ := 100*n+100

def Inv (μ : ℕ → ℤ) (x : ℕ → ℤ) (color : ℕ → ℕ)
    (src colors dst n want : ℕ) (scale : ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ ν : ℕ → ℤ,
    σ = ⟨frame [src,colors,dst,n,want,scale,(items x color want scale j).length,j],ν⟩ ∧
    Seg ν (dst+1) (items x color want scale j) ∧ SameOutside μ ν dst (n+1)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {p src colors dst n want U : ℕ} {scale : ℤ} {μ : ℕ → ℤ}
    (hmain : P[p]? = some body) (x : ℕ → ℤ) (color : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (h3 : (3 : ℤ) ≤ lim.word)
    (hsrc : src+n ≤ dst) (hcolors : colors+n ≤ dst) (hspace : dst+(n+1) ≤ lim.space)
    (hwant : want < 3) (hscale : |scale| ≤ 1) (hU : (U : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (src+i) = x i)
    (hcolorRead : ∀ i < n, μ (colors+i) = (color i : ℤ))
    (hcolorLt : ∀ i < n, color i < 3) (hbound : ∀ i < n, |x i| ≤ (U : ℤ)) :
    Meets lim P p d [src,colors,dst,n,want,scale] μ (time n)
      (fun r ν => r = ((items x color want scale n).length : ℤ) ∧
        ν dst = ((items x color want scale n).length : ℤ) ∧
        Seg ν (dst+1) (items x color want scale n) ∧ SameOutside μ ν dst (n+1)) := by
  have hscaleBounds := abs_le.mp hscale
  have hnWord : (n : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : n ≤ lim.space)).trans hw
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (0 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  refine Ends.pieceThen (Ends.for (lim := lim) (P := P) (d := d)
    (i := 7) (hi := v 3) (body := roundBody) (T := 100*n+50)
    (Q := Inv μ x color src colors dst n want scale n)
    (Inv μ x color src colors dst n want scale) n 80
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    exact ⟨μ,by simp [update_frame_setLocal],by simp,SameOutside.refl⟩
  case round =>
    rintro j _ hj _ ⟨ν,rfl,hseg,hkeep⟩
    have hlen := items_length_le x color want scale j
    have hcr : ν (colors+j) = (color j : ℤ) :=
      (hkeep _ (Or.inl (by omega))).trans (hcolorRead j hj)
    have hxr : ν (src+j) = x j :=
      (hkeep _ (Or.inl (by omega))).trans (hread j hj)
    have hx : |scale*x j| ≤ lim.word := by
      rw [abs_mul]
      exact ((mul_le_mul hscale (hbound j hj) (abs_nonneg _) (by norm_num)).trans
        (by simpa using hU))
    have hxb := abs_le.mp hx
    have hc := hcolorLt j hj
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen (color j = want) (fun he => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcr, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcr] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcr] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hs : items x color want scale (j+1) = items x color want scale j ++ [scale*x j] := by
        rw [items_succ,if_pos he]
      have hslen : (items x color want scale (j+1)).length =
          (items x color want scale j).length+1 := by simp [hs]
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+1+(items x color want scale j).length) (scale*x j) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hxr, ]; first | omega | (ring_nf; omega)) | omega | (simp [hxr] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hxr] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((items x color want scale (j+1)).length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hslen, ]; first | omega | (ring_nf; omega)) | omega | (simp [hslen] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hslen] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      refine ⟨by simp,Function.update ν (dst+1+(items x color want scale j).length) (scale*x j),
        by simp [update_frame_setLocal],?_,?_⟩
      · rw [hs]
        exact hseg.snoc (scale*x j)
      · exact hkeep.update ⟨by omega,by omega⟩ _
    · have hs : items x color want scale (j+1) = items x color want scale j := by
        rw [items_succ,if_neg hn,List.append_nil]
      with_unfolding_none refine Ends.skip ?_
      exact ⟨by simp,ν,by simp [update_frame_setLocal,hs],by simpa [hs] using hseg,hkeep⟩
  case done =>
    intro σ _ h
    exact h
  case bound =>
    rintro j _ hj _ ⟨ν,rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨ν,rfl,hseg,hkeep⟩
    have hlen := items_length_le x color want scale n
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst ((items x color want scale n).length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((items x color want scale n).length : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp,by simp,hseg.update_out (Or.inl (by omega)) _,
      hkeep.update ⟨by omega,by omega⟩ _⟩

def program : Program := [body]

theorem program_meets {src colors dst n want U : ℕ} {scale : ℤ} {μ : ℕ → ℤ}
    (x : ℕ → ℤ) (color : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (h3 : (3 : ℤ) ≤ lim.word)
    (hsrc : src+n ≤ dst) (hcolors : colors+n ≤ dst) (hspace : dst+(n+1) ≤ lim.space)
    (hwant : want < 3) (hscale : |scale| ≤ 1) (hU : (U : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (src+i) = x i)
    (hcolorRead : ∀ i < n, μ (colors+i) = (color i : ℤ))
    (hcolorLt : ∀ i < n, color i < 3) (hbound : ∀ i < n, |x i| ≤ (U : ℤ)) :
    Meets lim program 0 d [src,colors,dst,n,want,scale] μ (time n)
      (fun r ν => r = ((items x color want scale n).length : ℤ) ∧
        ν dst = ((items x color want scale n).length : ℤ) ∧
        Seg ν (dst+1) (items x color want scale n) ∧ SameOutside μ ν dst (n+1)) :=
  meets rfl x color hw h3 hsrc hcolors hspace hwant hscale hU hread hcolorRead hcolorLt hbound

end ThreeSum.LightClassFilter
end

section
/-! unit: Submission.ThreeSum.LightColorIndex (from Submission/Submission/ThreeSum/LightColorIndex.lean) -/

/-!
# Actual evaluation of one member of the deterministic coloring family

Two calls to the checked mask-coordinate routine inspect the selected bits
of an original array index. Four literal color arguments determine the map
from bit patterns to the three colors. The cost is linear in the binary
width and independent of the numeric index magnitude.
-/

namespace ThreeSum.LightColorIndex

open Light LightSubsetAddress

variable {lim : Limits} {P : Program}

theorem erase_eq_iff_testBit_false {W m : ℕ} (hm : m < 2^W) (i : Fin W) :
    MaskErase.eraseMask W i.val m = m ↔ m.testBit i.val = false := by
  have h := MaskErase.eraseMask_ne_iff (MaskDecode.decode W m) i
  rw [MaskDecode.subsetMask_decode hm] at h
  simp only [MaskDecode.decode,Finset.mem_filter,Finset.mem_univ,true_and,
    Nat.mem_bitIndices] at h
  cases hb : m.testBit i.val <;> simp_all

def color {W : ℕ} (p : Coloring.Parameter W) (m : ℕ) : ℕ :=
  (p.2 (m.testBit p.1.1.val,m.testBit p.1.2.val)).val

theorem color_lt {W : ℕ} (p : Coloring.Parameter W) (m : ℕ) : color p m < 3 :=
  (p.2 _).isLt

/-- Width, index, two bit coordinates, four color-map entries, powers base. -/
def body (pErase : ℕ) : Stmt :=
  (Stmt.seq (
  .call pErase [v 0,v 2,v 1,v 0,v 8] 9 ) (Stmt.seq (
  .call pErase [v 0,v 3,v 1,v 0,v 8] 10 ) (
  .ite ((Cond.eq (v 9 ) ( v 1)))
    (.ite ((Cond.eq (v 10 ) ( v 1))) (.set 0 (v 4)) (.set 0 (v 5)))
    (.ite ((Cond.eq (v 10 ) ( v 1))) (.set 0 (v 6)) (.set 0 (v 7)))
)))

def time (W : ℕ) : ℕ := 2*LightMaskErase.time W+150

theorem meets {pMain pErase W m powers d : ℕ}
    (hmain : P[pMain]? = some (body pErase))
    (herase : P[pErase]? = some (LightMaskErase.body pErase))
    (μ : ℕ → ℤ) (p : Coloring.Parameter W)
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hpowers : Powers μ powers W) (hm : m < 2^W) (hd : d+W+1 ≤ lim.depth) :
    Meets lim P pMain d [W,m,p.1.1.val,p.1.2.val,
      (p.2 (false,false)).val,(p.2 (false,true)).val,
      (p.2 (true,false)).val,(p.2 (true,true)).val,powers] μ (time W)
      (fun r μ' => r = (color p m : ℤ) ∧ μ' = μ) := by
  have ha := p.1.1.isLt
  have hb := p.1.2.isLt
  have h00 := (p.2 (false,false)).isLt
  have h01 := (p.2 (false,true)).isLt
  have h10 := (p.2 (true,false)).isLt
  have h11 := (p.2 (true,true)).isLt
  have htwo : (2 : ℤ) ≤ lim.word := by
    have h2 : 2^1 ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (by exact_mod_cast h2 : (2 : ℤ) ≤ ((2^(W+1) : ℕ) : ℤ)).trans hword
  have hmWord : (m : ℤ) ≤ lim.word := by
    have hpow : 2^W ≤ 2^(W+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (Int.ofNat_le.mpr (by omega : m ≤ 2^(W+1))).trans hword
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightMaskErase.meets herase μ hw hspace hword hpowers W p.1.1.val m le_rfl (by omega) hm (d+1) (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightMaskErase.meets herase μ hw hspace hword hpowers W p.1.1.val m le_rfl (by omega) hm (d+1) (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro erasedA μ₁ ⟨hA,hmemA⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₁
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightMaskErase.meets herase μ hw hspace hword hpowers W p.1.2.val m le_rfl (by omega) hm (d+1) (by omega)) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightMaskErase.meets herase μ hw hspace hword hpowers W p.1.2.val m le_rfl (by omega) hm (d+1) (by omega)) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro erasedB μ₂ ⟨hB,hmemB⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen (erasedA = (m : ℤ)) (fun heA => ?_) (fun hnA => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have hbitA := (erase_eq_iff_testBit_false hm p.1.1).mp
      (by exact_mod_cast hA.symm.trans heA)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen (erasedB = (m : ℤ)) (fun heB => ?_) (fun hnB => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hbitB := (erase_eq_iff_testBit_false hm p.1.2).mp
        (by exact_mod_cast hB.symm.trans heB)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((p.2 (false,false)).val : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [color,hbitA,hbitB],rfl⟩
    · have hbitB : m.testBit p.1.2.val = true := by
        cases h : m.testBit p.1.2.val
        · have he := (erase_eq_iff_testBit_false hm p.1.2).mpr h
          exact False.elim (hnB (by simpa [he] using hB))
        · rfl
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((p.2 (false,true)).val : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [color,hbitA,hbitB],rfl⟩
  · have hbitA : m.testBit p.1.1.val = true := by
      cases h : m.testBit p.1.1.val
      · have he := (erase_eq_iff_testBit_false hm p.1.1).mpr h
        exact False.elim (hnA (by simpa [he] using hA))
      · rfl
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen (erasedB = (m : ℤ)) (fun heB => ?_) (fun hnB => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hbitB := (erase_eq_iff_testBit_false hm p.1.2).mp
        (by exact_mod_cast hB.symm.trans heB)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((p.2 (true,false)).val : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [color,hbitA,hbitB],rfl⟩
    · have hbitB : m.testBit p.1.2.val = true := by
        cases h : m.testBit p.1.2.val
        · have he := (erase_eq_iff_testBit_false hm p.1.2).mpr h
          exact False.elim (hnB (by simpa [he] using hB))
        · rfl
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen ((p.2 (true,true)).val : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskErase.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [color,hbitA,hbitB],rfl⟩

def program : Program := [body 1,LightMaskErase.body 1]

theorem program_meets {W m powers d : ℕ} (μ : ℕ → ℤ) (p : Coloring.Parameter W)
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : powers+(W+1) ≤ lim.space)
    (hword : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word)
    (hpowers : Powers μ powers W) (hm : m < 2^W) (hd : d+W+1 ≤ lim.depth) :
    Meets lim program 0 d [W,m,p.1.1.val,p.1.2.val,
      (p.2 (false,false)).val,(p.2 (false,true)).val,
      (p.2 (true,false)).val,(p.2 (true,true)).val,powers] μ (time W)
      (fun r μ' => r = (color p m : ℤ) ∧ μ' = μ) :=
  meets rfl rfl μ p hw hspace hword hpowers hm hd

theorem time_bound (W : ℕ) : time W ≤ 300*(W+1) := by
  unfold time LightMaskErase.time
  omega

end ThreeSum.LightColorIndex
end

section
/-! unit: Submission.ThreeSum.ColorClassLists (from Submission/Submission/ThreeSum/ColorClassLists.lean) -/

/-!
# Exact original-position semantics of the constructed color-class lists

The machine keeps repeated values within a class and negates the third
class. The list membership witnesses are original positions. Any binary
width large enough for the indices suffices for the deterministic family.
-/

namespace ThreeSum.ColorClassLists

open LightClassFilter

def value {n : ℕ} (x : Fin n → ℤ) (i : ℕ) : ℤ := if hi : i < n then x ⟨i,hi⟩ else 0

@[simp] theorem value_fin {n : ℕ} (x : Fin n → ℤ) (i : Fin n) : value x i.val = x i := by
  simp [value,i.isLt]

def indexColor {n W : ℕ} (p : Coloring.Parameter W) (i : Fin n) : Fin 3 :=
  p.2 (i.val.testBit p.1.1.val,i.val.testBit p.1.2.val)

def classList {n W : ℕ} (p : Coloring.Parameter W) (x : Fin n → ℤ)
    (c : ℕ) (scale : ℤ) : List ℤ :=
  items (value x) (LightColorIndex.color p) c scale n

theorem mem_classList {n W : ℕ} (p : Coloring.Parameter W) (x : Fin n → ℤ)
    (c : Fin 3) (z : ℤ) :
    z ∈ classList p x c.val 1 ↔ z ∈ Coloring.values x (indexColor p) c := by
  rw [classList,mem_items,Coloring.mem_values]
  simp only [one_mul]
  constructor
  · rintro ⟨i,hi,hc,hx⟩
    refine ⟨⟨i,hi⟩,Fin.ext hc,?_⟩
    simpa only [← value_fin x ⟨i,hi⟩] using hx
  · rintro ⟨i,hc,hx⟩
    exact ⟨i.val,i.isLt,congrArg Fin.val hc,by simpa using hx⟩

theorem mem_negClassList {n W : ℕ} (p : Coloring.Parameter W) (x : Fin n → ℤ) (z : ℤ) :
    z ∈ classList p x 2 (-1) ↔ z ∈ Coloring.negValues x (indexColor p) := by
  rw [classList,mem_items,Coloring.mem_negValues]
  simp only [neg_one_mul]
  constructor
  · rintro ⟨i,hi,hc,hx⟩
    refine ⟨⟨i,hi⟩,Fin.ext hc,?_⟩
    simpa only [← value_fin x ⟨i,hi⟩] using hx
  · rintro ⟨i,hc,hx⟩
    exact ⟨i.val,i.isLt,congrArg Fin.val hc,by simpa using hx⟩

theorem length_classList_le {n W : ℕ} (p : Coloring.Parameter W) (x : Fin n → ℤ)
    (c : ℕ) (scale : ℤ) : (classList p x c scale).length ≤ n :=
  items_length_le ..

theorem items_lengths_sum (x : ℕ → ℤ) (color : ℕ → ℕ) (hcolor : ∀ i, color i < 3) (n : ℕ) :
    (items x color 0 1 n).length + (items x color 1 1 n).length +
      (items x color 2 (-1) n).length = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc := hcolor n
    have hc' : color n = 0 ∨ color n = 1 ∨ color n = 2 := by omega
    rcases hc' with he | he | he <;>
      simp only [items_succ,he] <;> norm_num at * <;> omega

theorem class_lengths_sum {n W : ℕ} (p : Coloring.Parameter W) (x : Fin n → ℤ) :
    (classList p x 0 1).length + (classList p x 1 1).length +
      (classList p x 2 (-1)).length = n :=
  items_lengths_sum _ _ (LightColorIndex.color_lt p) n

def witness {n W : ℕ} (p : Coloring.Parameter W) (x : Fin n → ℤ) : Prop :=
  ∃ a ∈ classList p x 0 1, ∃ b ∈ classList p x 1 1,
    ∃ c ∈ classList p x 2 (-1), a+b=c

theorem witness_iff {n W : ℕ} (p : Coloring.Parameter W) (x : Fin n → ℤ) :
    witness p x ↔ Coloring.ThreeSetWitness
      (Coloring.values x (indexColor p) 0) (Coloring.values x (indexColor p) 1)
      (Coloring.negValues x (indexColor p)) := by
  unfold witness Coloring.ThreeSetWitness
  have h0 (z : ℤ) : z ∈ classList p x 0 1 ↔ z ∈ Coloring.values x (indexColor p) 0 :=
    mem_classList p x (0 : Fin 3) z
  have h1 (z : ℤ) : z ∈ classList p x 1 1 ↔ z ∈ Coloring.values x (indexColor p) 1 :=
    mem_classList p x (1 : Fin 3) z
  simp only [h0,h1,mem_negClassList]

theorem bits_injective {n W : ℕ} (hn : n ≤ 2^W) :
    Function.Injective (fun i : Fin n => fun j : Fin W => i.val.testBit j.val) := by
  intro i j he
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < W
  · exact congrFun he ⟨k,hk⟩
  · have hp : 2^W ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (i.isLt.trans_le (hn.trans hp)),
      Nat.testBit_eq_false_of_lt (j.isLt.trans_le (hn.trans hp))]

/-- Every original distinct-position zero sum appears in one of the actual
list triples, for any machine-computed sufficient width. -/
theorem reduction_correct {n W : ℕ} (x : Fin n → ℤ) (hn : n ≤ 2^W) :
    Coloring.DistinctZeroSum x ↔ ∃ p : Coloring.Parameter W, witness p x := by
  constructor
  · rintro ⟨i,j,k,hij,hik,hjk,hsum⟩
    obtain ⟨p,hi,hj,hk⟩ := Coloring.exists_separating_parameter
      (fun he => hij (bits_injective hn he)) (fun he => hik (bits_injective hn he))
      (fun he => hjk (bits_injective hn he))
    refine ⟨p,(witness_iff p x).mpr ?_⟩
    refine ⟨x i,(Coloring.mem_values x (indexColor p) 0 _).mpr ⟨i,hi,rfl⟩,
      x j,(Coloring.mem_values x (indexColor p) 1 _).mpr ⟨j,hj,rfl⟩,
      -x k,(Coloring.mem_negValues x (indexColor p) _).mpr ⟨k,hk,rfl⟩,?_⟩
    omega
  · rintro ⟨p,hp⟩
    obtain ⟨a,ha,b,hb,c,hc,he⟩ := (witness_iff p x).mp hp
    obtain ⟨i,hi,rfl⟩ := (Coloring.mem_values x (indexColor p) 0 a).mp ha
    obtain ⟨j,hj,rfl⟩ := (Coloring.mem_values x (indexColor p) 1 b).mp hb
    obtain ⟨k,hk,rfl⟩ := (Coloring.mem_negValues x (indexColor p) c).mp hc
    exact ⟨i,j,k,by intro heq; subst j; simp_all,
      by intro heq; subst k; simp_all,
      by intro heq; subst k; simp_all,by omega⟩

end ThreeSum.ColorClassLists
end

section
/-! unit: Submission.ThreeSum.ColorParameters (from Submission/Submission/ThreeSum/ColorParameters.lean) -/

/-!
# A literal small coloring-parameter order

There are exactly 81*W² integer slots. Four ternary digits select the
color map, and the remaining quotient selects its two binary coordinates.
The inverse code proves that every separating parameter is present.
-/

namespace ThreeSum.ColorParameters

def count (W : ℕ) : ℕ := 81*W^2

def colorMap (a b c d : Fin 3) : (Bool × Bool) → Fin 3
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

def data (W t : ℕ) : List ℤ :=
  [t/81/W,t/81%W,t/27%3,t/9%3,t/3%3,t%3]

theorem width_pos {W t : ℕ} (ht : t < count W) : 0 < W := by
  by_contra hn
  have hw : W=0 := by omega
  simp [count,hw] at ht

theorem coordinate_bounds {W t : ℕ} (ht : t < count W) :
    t/81/W < W ∧ t/81%W < W := by
  have hw := width_pos ht
  have hq : t/81 < W*W := (Nat.div_lt_iff_lt_mul (by decide : 0 < 81)).mpr (by
    simpa only [count,pow_two,Nat.mul_comm] using ht)
  exact ⟨(Nat.div_lt_iff_lt_mul hw).mpr hq,Nat.mod_lt _ hw⟩

def parameter {W t : ℕ} (ht : t < count W) : Coloring.Parameter W :=
  ((⟨t/81/W,(coordinate_bounds ht).1⟩,⟨t/81%W,(coordinate_bounds ht).2⟩),
    colorMap ⟨t/27%3,Nat.mod_lt _ (by decide)⟩ ⟨t/9%3,Nat.mod_lt _ (by decide)⟩
      ⟨t/3%3,Nat.mod_lt _ (by decide)⟩ ⟨t%3,Nat.mod_lt _ (by decide)⟩)

def fields {W : ℕ} (p : Coloring.Parameter W) : List ℤ :=
  [p.1.1.val,p.1.2.val,(p.2 (false,false)).val,(p.2 (false,true)).val,
    (p.2 (true,false)).val,(p.2 (true,true)).val]

theorem fields_parameter {W t : ℕ} (ht : t < count W) : fields (parameter ht)=data W t := rfl

def index {W : ℕ} (p : Coloring.Parameter W) : ℕ :=
  ((((p.1.1.val*W+p.1.2.val)*3+(p.2 (false,false)).val)*3+
    (p.2 (false,true)).val)*3+(p.2 (true,false)).val)*3+(p.2 (true,true)).val

theorem coordinate_pair_lt {W : ℕ} (p : Coloring.Parameter W) :
    p.1.1.val*W+p.1.2.val < W*W := by
  calc
    _ < p.1.1.val*W+W := Nat.add_lt_add_left p.1.2.isLt _
    _ = (p.1.1.val+1)*W := by ring
    _ ≤ W*W := Nat.mul_le_mul_right _ (by omega)

theorem index_lt {W : ℕ} (p : Coloring.Parameter W) : index p < count W := by
  have hp := coordinate_pair_lt p
  have h0 := (p.2 (false,false)).isLt
  have h1 := (p.2 (false,true)).isLt
  have h2 := (p.2 (true,false)).isLt
  have h3 := (p.2 (true,true)).isLt
  unfold index count
  rw [pow_two]
  omega

theorem parameter_index {W : ℕ} (p : Coloring.Parameter W) : parameter (index_lt p)=p := by
  have hw : 0 < W := by have := p.1.1.isLt; omega
  have h0 := (p.2 (false,false)).isLt
  have h1 := (p.2 (false,true)).isLt
  have h2 := (p.2 (true,false)).isLt
  have h3 := (p.2 (true,true)).isLt
  have hq : index p/81=p.1.1.val*W+p.1.2.val := by unfold index; omega
  have hi : index p/81/W=p.1.1.val := by
    rw [hq,Nat.add_comm,Nat.add_mul_div_right _ _ hw,Nat.div_eq_of_lt p.1.2.isLt]
    simp
  have hj : index p/81%W=p.1.2.val := by
    rw [hq,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt p.1.2.isLt]
  apply Prod.ext
  · exact Prod.ext (Fin.ext hi) (Fin.ext hj)
  · funext xy
    rcases xy with ⟨x,y⟩
    cases x <;> cases y <;> apply Fin.ext <;> dsimp [parameter,colorMap] <;> unfold index <;> omega

def parameters (W : ℕ) : List (Coloring.Parameter W) :=
  List.ofFn fun t : Fin (count W) => parameter t.isLt

theorem mem_parameters {W : ℕ} (p : Coloring.Parameter W) : p ∈ parameters W := by
  apply List.mem_ofFn.mpr
  exact ⟨⟨index p,index_lt p⟩,parameter_index p⟩

theorem reduction_correct {n W : ℕ} (x : Fin n→ℤ) (hn : n ≤ 2^W) :
    Coloring.DistinctZeroSum x ↔
      ∃ t, ∃ ht : t < count W, ColorClassLists.witness (parameter ht) x := by
  rw [ColorClassLists.reduction_correct x hn]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨index p,index_lt p,by simpa only [parameter_index] using hp⟩
  · rintro ⟨t,ht,hp⟩
    exact ⟨parameter ht,hp⟩

end ThreeSum.ColorParameters
end

section
/-! unit: Submission.ThreeSum.ColorScan (from Submission/Submission/ThreeSum/ColorScan.lean) -/

/-! # Correctness of a prefix of the literal coloring family -/

namespace ThreeSum.ColorScan

open ColorParameters

def Hit {n : ℕ} (x : Fin n → ℤ) (W t : ℕ) : Prop :=
  ∃ i, ∃ hi : i < count W, i < t ∧ ColorClassLists.witness (parameter hi) x

theorem hit_zero {n W : ℕ} (x : Fin n → ℤ) : ¬ Hit x W 0 := by
  rintro ⟨i,hi,hlt,_⟩
  omega

theorem hit_mono {n W a b : ℕ} {x : Fin n → ℤ} (hab : a ≤ b) :
    Hit x W a → Hit x W b := by
  rintro ⟨i,hi,hlt,hx⟩
  exact ⟨i,hi,hlt.trans_le hab,hx⟩

theorem hit_succ {n W t : ℕ} (x : Fin n → ℤ) (ht : t < count W) :
    Hit x W (t+1) ↔ Hit x W t ∨ ColorClassLists.witness (parameter ht) x := by
  constructor
  · rintro ⟨i,hi,hlt,hx⟩
    by_cases he : i=t
    · subst i
      exact Or.inr hx
    · exact Or.inl ⟨i,hi,by omega,hx⟩
  · rintro (⟨i,hi,hlt,hx⟩ | hx)
    · exact ⟨i,hi,by omega,hx⟩
    · exact ⟨t,ht,by omega,hx⟩

theorem hit_complete {n W : ℕ} (x : Fin n → ℤ) (hn : n ≤ 2^W) :
    Hit x W (count W) ↔ Coloring.DistinctZeroSum x := by
  rw [ColorParameters.reduction_correct x hn]
  constructor
  · rintro ⟨i,hi,_,hx⟩
    exact ⟨i,hi,hx⟩
  · rintro ⟨i,hi,hx⟩
    exact ⟨i,hi,hi,hx⟩

end ThreeSum.ColorScan
end

section
/-! unit: Submission.ThreeSum.LightWeightGather (from Submission/Submission/ThreeSum/LightWeightGather.lean) -/

/-!
# Gathering selected coefficient rows

The selection array contains ordinary candidate indices. This fixed program
reads each selected index and copies its whole coefficient row into the
corresponding schedule occurrence. Repeated selections are retained.
-/

namespace ThreeSum.LightWeightGather

open Light

set_option maxHeartbeats 1000000

def body (pCopy : ℕ) : Stmt :=
  .for 5 (v 3) (
    (Stmt.seq (
    .set 6 (M ((Expr.op Op.add (v 0 ) ( v 5)))) ) (
    .call pCopy [(Expr.op Op.add (v 1 ) ( (Expr.op Op.mul (v 6 ) ( v 4)))),(Expr.op Op.add (v 2 ) ( (Expr.op Op.mul (v 5 ) ( v 4)))),v 4] 7)))

def time (rows width : ℕ) : ℕ := rows*(copyTime width+100)+6
def word (N rows width : ℕ) : ℕ := N+rows+width+1

def Inv (μ : ℕ → ℤ) (indices src dst rows width : ℕ) (select : ℕ → ℕ)
    (i : ℕ) (σ : State) : Prop :=
  ∃ (x r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [indices,src,dst,rows,width,i,x,r],μ'⟩ ∧
    (∀ j < i, ∀ a < width, μ' (dst+j*width+a) = μ (src+select j*width+a)) ∧
    SameOutside μ μ' dst (rows*width)

structure Procs (P : Program) (pMain : ℕ) where
  pCopy : ℕ
  copy : P[pCopy]? = some copyBody
  main : P[pMain]? = some (body pCopy)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {indices src dst N rows width : ℕ} (select : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hindices : indices+rows ≤ dst) (hsrc : src+N*width ≤ dst)
    (hspace : dst+rows*width ≤ lim.space)
    (hword : (word N rows width : ℤ) ≤ lim.word)
    (hselect : ∀ i < rows, select i < N)
    (hread : ∀ i < rows, μ (indices+i) = (select i : ℤ)) :
    Meets lim P pMain d [indices,src,dst,rows,width] μ (time rows width)
      (fun _ μ' =>
        (∀ i < rows, ∀ a < width, μ' (dst+i*width+a) = μ (src+select i*width+a)) ∧
        SameOutside μ μ' dst (rows*width)) := by
  have hbudget (x : ℕ) (hx : x ≤ word N rows width) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hNWord := hbudget N (by unfold word; omega)
  have hrowsWord := hbudget rows (by unfold word; omega)
  have hwidthWord := hbudget width (by unfold word; omega)
  have h1Word := hbudget 1 (by unfold word; omega)
  apply Meets.of_body S.main
  unfold body time
  refine Ends.for (Inv μ indices src dst rows width select) rows
    (copyTime width+92) ?_ ?_ ?_ ?_
  · refine ⟨0,0,μ,?_,?_,SameOutside.refl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 2).symm)
    · intro j hj; omega
  · rintro i _ hi _ ⟨x,r,μ',rfl,written,kept⟩
    have hs := hselect i hi
    have hsi := Nat.mul_le_mul_right width (show select i+1 ≤ N by omega)
    have hdi := Nat.mul_le_mul_right width (show i+1 ≤ rows by omega)
    simp only [Nat.add_mul,one_mul] at hsi hdi
    have hsource : src+select i*width+width ≤ dst := by omega
    have hdest : dst+i*width+width ≤ lim.space := by omega
    have hselWord : (select i : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (Nat.le_of_lt hs)).trans hNWord
    have hmulSrc : (select i : ℤ)*width ≤ lim.word := by
      have h : select i*width ≤ lim.space := by omega
      exact (by exact_mod_cast h : (select i : ℤ)*width ≤ (lim.space : ℤ)).trans hw
    have hmulDst : (i : ℤ)*width ≤ lim.word := by
      have h : i*width ≤ lim.space := by omega
      exact (by exact_mod_cast h : (i : ℤ)*width ≤ (lim.space : ℤ)).trans hw
    have hr : μ' (indices+i) = (select i : ℤ) := by
      rw [kept _ (Or.inl (by omega))]
      exact hread i hi
    have hsourceAddr : ((src : ℤ)+(select i : ℤ)*width).toNat = src+select i*width := by
      norm_cast
    have hdestAddr : ((dst : ℤ)+(i : ℤ)*width).toNat = dst+i*width := by norm_cast
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (select i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr, ]; first | omega | (ring_nf; omega)) | omega | (simp [hr] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hcall := copy_meets (d := d+1) (μ := μ')
      (src := src+select i*width) (dst := dst+i*width) (n := width)
      S.copy hw (by omega) hdest (Or.inl (by omega))
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hsourceAddr, hdestAddr, ]; first | omega | (ring_nf; omega)) | omega | (simp [hsourceAddr, hdestAddr] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hsourceAddr, hdestAddr] <;> omega)
      on_goal -1 => (rintro value μ₁ ⟨hcopied,hkept⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,select i,value,μ₁,by simp [update_frame_setLocal],?_,?_⟩
    · intro j hj a ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · have hjm := Nat.mul_le_mul_right width (show j+1 ≤ i by omega)
        simp only [Nat.add_mul,one_mul] at hjm
        rw [hkept _ (Or.inl (by omega))]
        exact written j hj a ha
      · rw [hcopied a ha,kept _ (Or.inl (by omega))]
    · intro a ha
      rw [hkept a (by unfold Outside at *; omega)]
      exact kept a ha
  · rintro _ _ ⟨x,r,μ',rfl,written,kept⟩
    exact ⟨written,kept⟩
  · rintro i _ _ _ ⟨x,r,μ',rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program := [body 1,copyBody]

def programProcs : Procs program 0 := ⟨1,rfl,rfl⟩

theorem time_bound (rows width : ℕ) :
    time rows width ≤ 130*(rows+1)*(width+1) := by
  unfold time copyTime
  nlinarith

end ThreeSum.LightWeightGather
end

section
/-! unit: Submission.ThreeSum.LightLocalCoverHost (from Submission/Submission/ThreeSum/LightLocalCoverHost.lean) -/

/-!
# Constructing the exact local schedule and its retained tables

This fixed program constructs every candidate table, executes the unchanged
first-maximum greedy routine, and gathers the selected coefficient rows.
Its output contains the original schedule maps in exact occurrence order,
including ties and repetitions, and retains both candidate count tables.
-/

namespace ThreeSum.LightLocalCoverHost

open Light LocalCoverBounds GlobalEncoding LightLocalCoverSchedule LightLocalCoverTables

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def body (pMatrix pGreedy pGather : ℕ) : Stmt :=
  (Stmt.seq (
  .call pMatrix [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13] 16 ) (Stmt.seq (
  .set 17 ((Expr.op Op.mul (v 1 ) ( v 1))) ) (Stmt.seq (
  .call pGreedy [v 12,v 13,v 2,v 17,v 14] 16 ) (Stmt.seq (
  .set 18 ((Expr.op Op.mul (k 2 ) ( v 0))) ) (Stmt.seq (
  .call pGather [v 16,v 7,v 15,v 14,v 18] 16 ) (
  .set 0 (v 15)
))))))

def time (h : ℕ) : ℕ :=
  LightLocalCoverMatrix.time (512*h) (LocalMaskGraph.vertexCount (512*h) h) (localPrime h) (rows h)+
  LightCoverGreedy.time (rows h) (cols h) (scheduleSize h)+
  LightWeightGather.time (scheduleSize h) (2*(512*h))+200

def word (h : ℕ) : ℕ :=
  LightLocalCoverCandidate.word (512*h) (LocalMaskGraph.vertexCount (512*h) h)
    (localPrime h) (localBucketCap h) (rows h)+
  LightWeightGather.word (rows h) (scheduleSize h) (2*(512*h))

structure Procs (P : Program) (pMain : ℕ) where
  pMatrix : ℕ
  pGreedy : ℕ
  pGather : ℕ
  matrix : LightLocalCoverMatrix.Procs P pMatrix
  greedy : LightCoverGreedy.Procs P pGreedy
  gather : LightWeightGather.Procs P pGather
  main : P[pMain]? = some (body pMatrix pGreedy pGather)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {h masks bitPtr maps raw0 raw1 hist0 hist1 matrixPtr work scheduleMaps : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+6 ≤ lim.depth)
    (hspace : LightLocalCoverCandidate.space work (512*h)
      (LocalMaskGraph.vertexCount (512*h) h) (localPrime h) ≤ lim.space)
    (hmasks : masks+LocalMaskGraph.vertexCount (512*h) h ≤ maps)
    (hbits : bitPtr+LocalMaskGraph.vertexCount (512*h) h*(512*h) ≤ maps)
    (hmaps : maps+rows h*(2*(512*h)) ≤ raw0)
    (hraw0 : raw0+2*LocalMaskGraph.vertexCount (512*h) h ≤ raw1)
    (hraw1 : raw1+2*LocalMaskGraph.vertexCount (512*h) h ≤ hist0)
    (hhist0 : hist0+rows h*localPrime h ≤ hist1)
    (hhist1 : hist1+rows h*localPrime h ≤ matrixPtr)
    (hmatrix : matrixPtr+rows h*cols h ≤ work)
    (hschedule : work+LightCoverGreedy.total (rows h) (cols h) (scheduleSize h) ≤ scheduleMaps)
    (houtSpace : scheduleMaps+scheduleSize h*(2*(512*h)) ≤ lim.space)
    (hword : (word h : ℤ) ≤ lim.word)
    (hmaskRead : ∀ i < LocalMaskGraph.vertexCount (512*h) h,
      μ (masks+i) = (LocalMaskGraph.maskAt (512*h) h i : ℤ))
    (hbitsRead : ∀ i < LocalMaskGraph.vertexCount (512*h) h, ∀ j < 512*h,
      μ (bitPtr+i*(512*h)+j) = (LocalCoverMatrix.bits (512*h) h i j : ℤ)) :
    Meets lim P pMain d
      [512*h,localPrime h,rows h,LocalMaskGraph.vertexCount (512*h) h,localBucketCap h,
        masks,bitPtr,maps,raw0,raw1,hist0,hist1,matrixPtr,work,scheduleSize h,scheduleMaps]
      μ (time h)
      (fun r ν => r = (scheduleMaps : ℤ) ∧
        Data ν h maps hist0 hist1 matrixPtr ∧ ScheduleRows ν h scheduleMaps ∧
        (∀ s : Occurrence h,
          ν (LightCoverGreedy.out work (rows h) (cols h)+s.val) = (candidateAt h s : ℤ)) ∧
        Kept μ ν maps) := by
  have hwork : work ≤ lim.space := by unfold LightLocalCoverCandidate.space at hspace; omega
  have hscheduleWork : work ≤ scheduleMaps := by omega
  have hbudget (x : ℕ) (hx : x ≤ word h) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hmatrixWord := hbudget
    (LightLocalCoverCandidate.word (512*h) (LocalMaskGraph.vertexCount (512*h) h)
      (localPrime h) (localBucketCap h) (rows h)) (by unfold word; omega)
  have hgatherWord := hbudget
    (LightWeightGather.word (rows h) (scheduleSize h) (2*(512*h))) (by unfold word; omega)
  have hLWord := hbudget (512*h) (by unfold word LightWeightGather.word; omega)
  have hWWord := hbudget (2*(512*h)) (by unfold word LightWeightGather.word; omega)
  have hWWordZ : (2 : ℤ)*(512*(h : ℤ)) ≤ lim.word := by exact_mod_cast hWWord
  have h2Word := hbudget 2 (by
    unfold word LightLocalCoverCandidate.word LightPairFlags.word
    omega)
  have hpWord := hbudget (localPrime h) (by
    unfold word LightLocalCoverCandidate.word LightPairFlags.word
    omega)
  have hp2Word := hbudget (localPrime h*localPrime h) (by
    unfold word LightLocalCoverCandidate.word LightPairFlags.word
    omega)
  have hp2WordZ : (localPrime h : ℤ)*localPrime h ≤ lim.word := by exact_mod_cast hp2Word
  have hNWord := hbudget (rows h) (by unfold word LightWeightGather.word; omega)
  have hTWord := hbudget (scheduleSize h) (by unfold word LightWeightGather.word; omega)
  have hnWord := hbudget (LocalMaskGraph.vertexCount (512*h) h) (by
    unfold word LightLocalCoverCandidate.word LightPairFlags.word
    omega)
  have hcapWord := hbudget (localBucketCap h) (by
    unfold word LightLocalCoverCandidate.word LightPairFlags.word
    omega)
  have hn : 0 < LocalMaskGraph.vertexCount (512*h) h := Nat.choose_pos (by omega)
  have hmapsWork : maps+rows h*(2*(512*h)) ≤ work := by omega
  have hhist0Work : hist0+rows h*localPrime h ≤ work := by omega
  have hhist1Work : hist1+rows h*localPrime h ≤ work := by omega
  have hgreedySpace : work+LightCoverGreedy.total (rows h) (cols h) (scheduleSize h) ≤ lim.space := by omega
  have houtEnd : LightCoverGreedy.out work (rows h) (cols h)+scheduleSize h ≤ scheduleMaps := by
    unfold LightCoverGreedy.out LightCoverGreedy.total at *
    omega
  have hm := S.matrix.meets (d := d+1) (μ := μ) (L := 512*h)
    (n := LocalMaskGraph.vertexCount (512*h) h) (p := localPrime h) (cap := localBucketCap h)
    (N := rows h) (masks := masks) (bitPtr := bitPtr) (maps := maps) (raw0 := raw0)
    (raw1 := raw1) (hist0 := hist0) (hist1 := hist1) (dst := matrixPtr) (work := work)
    (LocalMaskGraph.maskAt (512*h) h) (LocalCoverMatrix.bits (512*h) h)
    (fun j => LocalMaskHashes.coeff false (candidate h j))
    (fun j => LocalMaskHashes.coeff true (candidate h j))
    hw (by omega) (localPrime_pos h) hn hspace hmasks hbits hmaps hraw0 hraw1 hhist0 hhist1
    hmatrix hmatrixWord hmaskRead (fun _ hi => (LocalMaskGraph.maskAt_spec hi).1) hbitsRead
    (fun i _ j _ => LightMaskBits.bit_le (512*h) (LocalMaskGraph.maskAt (512*h) h i) j)
    (by intro j _ i hi; simpa only [Bool.false_eq_true,ite_false,Nat.add_zero] using coeff_digit h j false ⟨i,hi⟩)
    (by intro j _ i hi; simpa only [ite_true] using coeff_digit h j true ⟨i,hi⟩)
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hm _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hm ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      on_goal -1 => (rintro vm μ₁ ⟨hdata₁,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have H₁ : Data μ₁ h maps hist0 hist1 matrixPtr := hdata₁
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (localPrime h*localPrime h : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hg := S.greedy.meets (d := d+1) (μ := μ₁) (src := matrixPtr) (activePtr := work)
    (rows := rows h) (cols := cols h) (rounds := scheduleSize h) (LightLocalCoverSchedule.matrix h)
    hw (by omega) (rows_pos h) hmatrix hgreedySpace
    (fun _ hi _ hr => H₁.matrix_read hi hr) (fun _ _ _ _ => LocalCoverMatrix.entry_le ..) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hg _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hg ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, cols, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, cols] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, cols] <;> omega)
      on_goal -1 => (rintro vg μ₂ ⟨hvg,hchoices,hactive,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have H₂ : Data μ₂ h maps hist0 hist1 matrixPtr :=
    H₁.of_kept (fun a ha => hkeep₂ a (Or.inl ha)) hmapsWork hhist0Work hhist1Work hmatrix
  have hselection : ∀ s < scheduleSize h,
      μ₂ (LightCoverGreedy.out work (rows h) (cols h)+s) = ((indices h).getD s 0 : ℤ) := by
    intro s hs
    have hs' : s < (indices h).length := by rw [indices_length]; exact hs
    have hr := hchoices s (by simpa only [List.length_map,BooleanGreedy.choices_length] using hs)
    rw [List.getD_eq_getElem _ _ hs']
    simpa only [List.getElem_map,indices] using hr
  have hselectionLt : ∀ s < scheduleSize h, (indices h).getD s 0 < rows h := by
    intro s hs
    exact candidateAt_lt h ⟨s,hs⟩
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (2*(512*h) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  have hc := S.gather.meets (d := d+1) (μ := μ₂)
    (indices := LightCoverGreedy.out work (rows h) (cols h)) (src := maps) (dst := scheduleMaps)
    (N := rows h) (rows := scheduleSize h) (width := 2*(512*h)) (fun s => (indices h).getD s 0)
    hw (by omega) houtEnd (by omega) houtSpace hgatherWord hselectionLt hselection
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, hvg, LightCoverGreedy.out, cols, ]; first | omega | (ring_nf; omega)) | omega | (simp [time, hvg, LightCoverGreedy.out, cols] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time, hvg, LightCoverGreedy.out, cols] <;> omega)
      on_goal -1 => (rintro vc μ₃ ⟨hcopy,hkeep₃⟩; try with_unfolding_none refine Ends.skip ?_))
  have H₃ : Data μ₃ h maps hist0 hist1 matrixPtr :=
    H₂.of_kept (fun a ha => hkeep₃ a (Or.inl (by omega))) hmapsWork hhist0Work hhist1Work hmatrix
  have hrows₃ : ScheduleRows μ₃ h scheduleMaps := H₂.gathered_schedule hcopy
  have hselection₃ : ∀ s : Occurrence h,
      μ₃ (LightCoverGreedy.out work (rows h) (cols h)+s.val) = (candidateAt h s : ℤ) := by
    intro s
    rw [hkeep₃ _ (Or.inl (by have hs := s.isLt; omega))]
    exact hselection s.val s.isLt
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (scheduleMaps : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨rfl,H₃,hrows₃,hselection₃,?_⟩
  intro a ha
  change μ₃ a = μ a
  rw [hkeep₃ a (Or.inl (by omega)),hkeep₂ a (Or.inl (by omega))]
  exact hkeep₁ a ha

def program : Program :=
  [body 1 20 25,LightLocalCoverMatrix.body 2,LightLocalCoverCandidate.body 3 8 15,
    LightWeightDecode.body 4 5,powTableBody,LightWeightRow.body 6,LightRadixDigit.body 7,
    LightSmallDivide.body,LightHashHistogram.body 9 11 13,LightMaskHashes.body 4 10,
    LightOneHot.body 10,LightResidues.residuesBody 12,emodBody,LightHistogram.histogramBody 14,
    fillBody,LightLocalCoverRow.body 16 19,LightPairFlags.body 7 17 18,LightBooleanDot.body,
    LightTrimTest.body,LightSupportMark.body 14,LightCoverGreedy.body 14 21 24,
    LightCoverSelect.body 22 23,LightCoverScores.body 17,LightMinimum.body,LightCoverUpdate.body,
    LightWeightGather.body 26,copyBody]

def programProcs : Procs program 0 :=
  ⟨1,20,25,⟨2,⟨3,8,15,⟨4,5,6,7,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨9,4,10,11,12,13,14,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨16,7,17,18,19,14,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,
    ⟨14,21,24,rfl,⟨22,17,23,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,⟨26,rfl,rfl⟩,rfl⟩

end ThreeSum.LightLocalCoverHost
end

section
/-! unit: Submission.ThreeSum.LightMaskBitTable (from Submission/Submission/ThreeSum/LightMaskBitTable.lean) -/

/-! # Constructing all Boolean coordinate rows for an enumerated mask list -/

namespace ThreeSum.LightMaskBitTable

open Light

set_option maxHeartbeats 1000000

def body (pBits : ℕ) : Stmt :=
  .for 5 (v 3) (.call pBits [v 0,M ((Expr.op Op.add (v 1 ) ( v 5))),(Expr.op Op.add (v 2 ) ( (Expr.op Op.mul (v 5 ) ( v 0)))),v 4] 6)

def time (L n : ℕ) : ℕ := n*(LightMaskBits.time L+70)+6

def Inv (μ : ℕ → ℤ) (mask : ℕ → ℕ)
    (L masks dst n work i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [L,masks,dst,n,work,i,r],μ'⟩ ∧
    (∀ j < i, ∀ a < L, μ' (dst+j*L+a) = (LightMaskBits.bit L (mask j) a : ℤ)) ∧
    KeptBut μ μ' work dst (n*L)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pBits pPowers pErase : ℕ}
    (hmain : P[pMain]? = some (body pBits))
    (hbits : P[pBits]? = some (LightMaskBits.body pPowers pErase))
    (hpowers : P[pPowers]? = some powTableBody)
    (herase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {L masks dst n work : ℕ} (mask : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+L+2 ≤ lim.depth)
    (hspace : work+(L+1) ≤ lim.space)
    (hmasks : masks+n ≤ dst) (hdst : dst+n*L ≤ work)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hread : ∀ i < n, μ (masks+i) = (mask i : ℤ))
    (hmaskLt : ∀ i < n, mask i < 2^L) :
    Meets lim P pMain d [L,masks,dst,n,work] μ (time L n)
      (fun _ μ' =>
        (∀ i < n, ∀ a < L, μ' (dst+i*L+a) = (LightMaskBits.bit L (mask i) a : ℤ)) ∧
        KeptBut μ μ' work dst (n*L)) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ mask L masks dst n work) n (LightMaskBits.time L+62) ?_ ?_ ?_ ?_
  · refine ⟨0,μ,?_,?_,fun _ _ => rfl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro j hj; omega
  · rintro i _ hi _ ⟨r,μ',rfl,written,kept⟩
    have hmr : μ' (masks+i) = (mask i : ℤ) :=
      (kept _ ⟨by omega,Or.inl (by omega)⟩).trans (hread i hi)
    have himul : (i+1)*L ≤ n*L := Nat.mul_le_mul_right L (by omega)
    have hrowCap : dst+i*L+L ≤ dst+n*L := by nlinarith
    have hrow : dst+i*L+L ≤ work := by nlinarith
    have hmulWord : ((i*L : ℕ) : ℤ) ≤ lim.word := by
      have hh : i*L ≤ lim.space := by omega
      exact (Int.ofNat_le.mpr hh).trans hw
    have haddr : ((dst : ℤ)+(i : ℤ)*L).toNat = dst+i*L := by
      rw [← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]
    have hc := LightMaskBits.meets (d := d+1) (μ := μ') (L := L) (m := mask i)
      (dst := dst+i*L) (work := work) hbits hpowers herase hw (by omega)
      hspace hrow hword (hmaskLt i hi)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmr, haddr, LightMaskBits.time, LightMaskErase.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmr, haddr, LightMaskBits.time, LightMaskErase.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmr, haddr, LightMaskBits.time, LightMaskErase.time] <;> omega)
      on_goal -1 => (rintro v μ₁ ⟨hrowValues,_,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
    have hkeepRow : KeptBut μ' μ₁ work (dst+i*L) L := hkeep₁
    refine ⟨by simp,v,μ₁,by simp [update_frame_setLocal],?_,?_⟩
    · intro j hj a ha
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · have hjmul : (j+1)*L ≤ i*L := Nat.mul_le_mul_right L (by omega)
        have hbefore : dst+j*L+a < dst+i*L := by nlinarith
        rw [hkeep₁ _ ⟨by omega,Or.inl hbefore⟩]
        exact written j hj a ha
      · exact hrowValues a ha
    · intro a ⟨ha,hout⟩
      rw [hkeepRow _ ⟨ha,by omega⟩]
      exact kept a ⟨ha,hout⟩
  · rintro _ _ ⟨r,μ',rfl,written,kept⟩
    exact ⟨written,kept⟩
  · rintro i _ _ _ ⟨r,μ',rfl,_,_⟩
    simp

def program : Program := [body 1,LightMaskBits.body 2 3,powTableBody,LightMaskErase.body 3]

end ThreeSum.LightMaskBitTable
end

section
/-! unit: Submission.ThreeSum.LightLocalCoverBuild (from Submission/Submission/ThreeSum/LightLocalCoverBuild.lean) -/

/-!
# A complete local-cover construction from the initialized parameters

The enumerated local vertices and their Boolean coordinate rows are built
inside this program. It then constructs all candidate tables, executes the
original greedy schedule, and gathers the exact occurrence coefficient
rows. There are no supplied mask, coefficient, histogram, or matrix tables.
-/

namespace ThreeSum.LightLocalCoverBuild

open Light LocalCoverBounds GlobalEncoding LightLocalCoverSchedule LightLocalCoverTables

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def body (pEnum pBits pHost : ℕ) : Stmt :=
  (Stmt.seq (
  .call pEnum [v 0,v 1,v 6,v 14] 17 ) (Stmt.seq (
  .call pBits [v 0,v 6,v 7,v 4,v 14] 17 ) (
  .call pHost [v 0,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16] 0
)))

def time (h : ℕ) : ℕ := LightSubsetEnumerationSetup.time (512*h) h+
  LightMaskBitTable.time (512*h) (LocalMaskGraph.vertexCount (512*h) h)+
  LightLocalCoverHost.time h+200

def word (h : ℕ) : ℕ := LightLocalCoverHost.word h+2^(512*h+1)

structure Procs (P : Program) (pMain : ℕ) where
  pEnum : ℕ
  pPowers : ℕ
  pEnumRec : ℕ
  pBits : ℕ
  pOneBits : ℕ
  pErase : ℕ
  pHost : ℕ
  enum : P[pEnum]? = some (LightSubsetEnumerationSetup.body pPowers pEnumRec)
  powers : P[pPowers]? = some powTableBody
  enumRec : P[pEnumRec]? = some (LightSubsetEnumeration.body pEnumRec)
  bits : P[pBits]? = some (LightMaskBitTable.body pOneBits)
  oneBits : P[pOneBits]? = some (LightMaskBits.body pPowers pErase)
  erase : P[pErase]? = some (LightMaskErase.body pErase)
  host : LightLocalCoverHost.Procs P pHost
  main : P[pMain]? = some (body pEnum pBits pHost)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {h masks bitPtr maps raw0 raw1 hist0 hist1 matrixPtr work scheduleMaps : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+7 ≤ lim.depth)
    (hspace : LightLocalCoverCandidate.space work (512*h)
      (LocalMaskGraph.vertexCount (512*h) h) (localPrime h) ≤ lim.space)
    (hmasks : masks+LocalMaskGraph.vertexCount (512*h) h ≤ bitPtr)
    (hbits : bitPtr+LocalMaskGraph.vertexCount (512*h) h*(512*h) ≤ maps)
    (hmaps : maps+rows h*(2*(512*h)) ≤ raw0)
    (hraw0 : raw0+2*LocalMaskGraph.vertexCount (512*h) h ≤ raw1)
    (hraw1 : raw1+2*LocalMaskGraph.vertexCount (512*h) h ≤ hist0)
    (hhist0 : hist0+rows h*localPrime h ≤ hist1)
    (hhist1 : hist1+rows h*localPrime h ≤ matrixPtr)
    (hmatrix : matrixPtr+rows h*cols h ≤ work)
    (hschedule : work+LightCoverGreedy.total (rows h) (cols h) (scheduleSize h) ≤ scheduleMaps)
    (houtSpace : scheduleMaps+scheduleSize h*(2*(512*h)) ≤ lim.space)
    (hword : (word h : ℤ) ≤ lim.word) :
    Meets lim P pMain d
      [512*h,h,localPrime h,rows h,LocalMaskGraph.vertexCount (512*h) h,localBucketCap h,
        masks,bitPtr,maps,raw0,raw1,hist0,hist1,matrixPtr,work,scheduleSize h,scheduleMaps]
      μ (time h)
      (fun r ν => r = (scheduleMaps : ℤ) ∧
        Data ν h maps hist0 hist1 matrixPtr ∧ ScheduleRows ν h scheduleMaps ∧
        (∀ s : Occurrence h,
          ν (LightCoverGreedy.out work (rows h) (cols h)+s.val) = (candidateAt h s : ℤ)) ∧
        Kept μ ν masks) := by
  have hwork : work ≤ lim.space := by unfold LightLocalCoverCandidate.space at hspace; omega
  have hpowSpace : work+(512*h+1) ≤ lim.space := by
    unfold LightLocalCoverCandidate.space at hspace
    omega
  have hmaskWork : masks+LocalMaskGraph.vertexCount (512*h) h ≤ work := by omega
  have hbitsWork : bitPtr+LocalMaskGraph.vertexCount (512*h) h*(512*h) ≤ work := by omega
  have hhostWord : (LightLocalCoverHost.word h : ℤ) ≤ lim.word := by
    have hb : LightLocalCoverHost.word h ≤ word h := Nat.le_add_right ..
    exact (Int.ofNat_le.mpr hb).trans hword
  have hpowerWord : ((2^(512*h+1) : ℕ) : ℤ) ≤ lim.word := by
    have hb : 2^(512*h+1) ≤ word h := Nat.le_add_left ..
    exact (Int.ofNat_le.mpr hb).trans hword
  have hbudget (x : ℕ) (hx : x ≤ LightLocalCoverHost.word h) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hhostWord
  have hLWord := hbudget (512*h) (by unfold LightLocalCoverHost.word LightWeightGather.word; omega)
  have hhWord : (h : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (by omega : h ≤ 512*h)).trans hLWord
  have hnWord := hbudget (LocalMaskGraph.vertexCount (512*h) h) (by
    unfold LightLocalCoverHost.word LightLocalCoverCandidate.word LightPairFlags.word
    omega)
  have hpWord := hbudget (localPrime h) (by
    unfold LightLocalCoverHost.word LightLocalCoverCandidate.word LightPairFlags.word
    omega)
  have hcapWord := hbudget (localBucketCap h) (by
    unfold LightLocalCoverHost.word LightLocalCoverCandidate.word LightPairFlags.word
    omega)
  have hNWord := hbudget (rows h) (by unfold LightLocalCoverHost.word LightWeightGather.word; omega)
  have hTWord := hbudget (scheduleSize h) (by unfold LightLocalCoverHost.word LightWeightGather.word; omega)
  apply Meets.of_body S.main
  unfold body time
  have he := LightSubsetEnumerationSetup.meets (d := d+1) (μ := μ) (L := 512*h) (k := h)
    (dst := masks) (work := work) S.enum S.powers S.enumRec hw hpowSpace hpowerWord
    (by omega) hmaskWork (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (he _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen he ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      on_goal -1 => (rintro ve μ₁ ⟨hve,hmaskSeg,hpowers,hkeep₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hmaskRead₁ : ∀ i < LocalMaskGraph.vertexCount (512*h) h,
      μ₁ (masks+i) = (LocalMaskGraph.maskAt (512*h) h i : ℤ) := by
    intro i hi
    have hi' : i < (SubsetAddress.enumerateLayer (512*h) h).length := by
      simpa only [SubsetAddress.enumerateLayer_length,LocalMaskGraph.vertexCount] using hi
    have he := hmaskSeg i (by simpa only [List.length_map] using hi')
    simpa only [LocalMaskGraph.maskAt,List.getD_eq_getElem _ _ hi',List.getElem_map] using he
  have hmaskLt : ∀ i < LocalMaskGraph.vertexCount (512*h) h,
      LocalMaskGraph.maskAt (512*h) h i < 2^(512*h) := fun _ hi => (LocalMaskGraph.maskAt_spec hi).1
  have hb := LightMaskBitTable.meets (d := d+1) (μ := μ₁) (L := 512*h) (masks := masks)
    (dst := bitPtr) (n := LocalMaskGraph.vertexCount (512*h) h) (work := work)
    S.bits S.oneBits S.powers S.erase (LocalMaskGraph.maskAt (512*h) h)
    hw (by omega) hpowSpace hmasks hbitsWork hpowerWord hmaskRead₁ hmaskLt
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hb ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      on_goal -1 => (rintro vb μ₂ ⟨hbitsRead,hkeep₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have hmaskRead₂ : ∀ i < LocalMaskGraph.vertexCount (512*h) h,
      μ₂ (masks+i) = (LocalMaskGraph.maskAt (512*h) h i : ℤ) := by
    intro i hi
    rw [hkeep₂ _ ⟨by omega,Or.inl (by omega)⟩]
    exact hmaskRead₁ i hi
  have hh := S.host.meets (d := d+1) (μ := μ₂) (h := h) (masks := masks) (bitPtr := bitPtr)
    (maps := maps) (raw0 := raw0) (raw1 := raw1) (hist0 := hist0) (hist1 := hist1)
    (matrixPtr := matrixPtr) (work := work) (scheduleMaps := scheduleMaps)
    hw (by omega) hspace (by omega) hbits hmaps hraw0 hraw1 hhist0 hhist1 hmatrix hschedule houtSpace
    hhostWord hmaskRead₂ hbitsRead
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hh _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hh ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, time, ]; first | omega | (ring_nf; omega)) | omega | (simp [time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, time] <;> omega)
      on_goal -1 => (rintro vh μ₃ ⟨hvh,hdata,hrows,hselection,hkeep₃⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨hvh,hdata,hrows,hselection,?_⟩
  intro a ha
  change μ₃ a = μ a
  rw [hkeep₃ a (by omega),hkeep₂ a ⟨by omega,Or.inl (by omega)⟩]
  exact hkeep₁ a ⟨by omega,Or.inl ha⟩

def program : Program :=
  [body 28 30 1,LightLocalCoverHost.body 2 21 26,LightLocalCoverMatrix.body 3,
    LightLocalCoverCandidate.body 4 9 16,LightWeightDecode.body 5 6,powTableBody,
    LightWeightRow.body 7,LightRadixDigit.body 8,LightSmallDivide.body,
    LightHashHistogram.body 10 12 14,LightMaskHashes.body 5 11,LightOneHot.body 11,
    LightResidues.residuesBody 13,emodBody,LightHistogram.histogramBody 15,fillBody,
    LightLocalCoverRow.body 17 20,LightPairFlags.body 8 18 19,LightBooleanDot.body,
    LightTrimTest.body,LightSupportMark.body 15,LightCoverGreedy.body 15 22 25,
    LightCoverSelect.body 23 24,LightCoverScores.body 18,LightMinimum.body,LightCoverUpdate.body,
    LightWeightGather.body 27,copyBody,LightSubsetEnumerationSetup.body 5 29,
    LightSubsetEnumeration.body 29,LightMaskBitTable.body 31,LightMaskBits.body 5 32,
    LightMaskErase.body 32]

def programProcs : Procs program 0 :=
  ⟨28,5,29,30,31,32,1,rfl,rfl,rfl,rfl,rfl,rfl,
    ⟨2,21,26,⟨3,⟨4,9,16,⟨5,6,7,8,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨10,5,11,12,13,14,15,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,
      ⟨17,8,18,19,20,15,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,
      ⟨15,22,25,rfl,⟨23,18,24,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,⟨27,rfl,rfl⟩,rfl⟩,rfl⟩

end ThreeSum.LightLocalCoverBuild
end

section
/-! unit: Submission.ThreeSum.LightLocalCoverLayout (from Submission/Submission/ThreeSum/LightLocalCoverLayout.lean) -/

/-! # A packed layout for the complete local-cover constructor -/

namespace ThreeSum.LightLocalCoverLayout

open Light LocalCoverBounds GlobalEncoding LightLocalCoverSchedule LightLocalCoverTables

def vertices (h : ℕ) : ℕ := LocalMaskGraph.vertexCount (512*h) h
def bitPtr (base h : ℕ) : ℕ := base+vertices h
def maps (base h : ℕ) : ℕ := bitPtr base h+vertices h*(512*h)
def raw0 (base h : ℕ) : ℕ := maps base h+rows h*(2*(512*h))
def raw1 (base h : ℕ) : ℕ := raw0 base h+2*vertices h
def hist0 (base h : ℕ) : ℕ := raw1 base h+2*vertices h
def hist1 (base h : ℕ) : ℕ := hist0 base h+rows h*localPrime h
def matrixPtr (base h : ℕ) : ℕ := hist1 base h+rows h*localPrime h
def work (base h : ℕ) : ℕ := matrixPtr base h+rows h*cols h
def scheduleMaps (base h : ℕ) : ℕ :=
  work base h+LightCoverGreedy.total (rows h) (cols h) (scheduleSize h)
def candidates (base h : ℕ) : ℕ := LightCoverGreedy.out (work base h) (rows h) (cols h)

def space (base h : ℕ) : ℕ :=
  max (LightLocalCoverCandidate.space (work base h) (512*h) (vertices h) (localPrime h))
    (scheduleMaps base h+scheduleSize h*(2*(512*h)))

theorem space_shift (base h : ℕ) : space base h = base+space 0 h := by
  unfold space scheduleMaps work matrixPtr hist1 hist0 raw1 raw0 maps bitPtr LightLocalCoverCandidate.space
  omega

theorem work_le_space (base h : ℕ) : work base h ≤ space base h := by
  have hm := Nat.le_max_left
    (LightLocalCoverCandidate.space (work base h) (512*h) (vertices h) (localPrime h))
    (scheduleMaps base h+scheduleSize h*(2*(512*h)))
  change LightLocalCoverCandidate.space (work base h) (512*h) (vertices h) (localPrime h) ≤ space base h at hm
  unfold LightLocalCoverCandidate.space at hm
  omega

theorem schedule_end_le_space (base h : ℕ) :
    scheduleMaps base h+scheduleSize h*(2*(512*h)) ≤ space base h := Nat.le_max_right ..

theorem build_meets {lim : Limits} {P : Program} {d pMain : ℕ}
    (S : LightLocalCoverBuild.Procs P pMain) {μ : ℕ → ℤ} {base h : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+512*h+7 ≤ lim.depth)
    (hspace : space base h ≤ lim.space) (hword : (LightLocalCoverBuild.word h : ℤ) ≤ lim.word) :
    Meets lim P pMain d
      [512*h,h,localPrime h,rows h,vertices h,localBucketCap h,base,bitPtr base h,maps base h,
        raw0 base h,raw1 base h,hist0 base h,hist1 base h,matrixPtr base h,work base h,
        scheduleSize h,scheduleMaps base h]
      μ (LightLocalCoverBuild.time h)
      (fun r ν => r = (scheduleMaps base h : ℤ) ∧
        Data ν h (maps base h) (hist0 base h) (hist1 base h) (matrixPtr base h) ∧
        ScheduleRows ν h (scheduleMaps base h) ∧
        (∀ s : Occurrence h, ν (candidates base h+s.val) = (candidateAt h s : ℤ)) ∧
        Kept μ ν base) := by
  exact S.meets hw hd ((Nat.le_max_left ..).trans hspace) le_rfl le_rfl le_rfl
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ((Nat.le_max_right ..).trans hspace) hword

end ThreeSum.LightLocalCoverLayout
end

section
/-! unit: Submission.ThreeSum.LightNatPower (from Submission/Submission/ThreeSum/LightNatPower.lean) -/

/-!
# Scalar integer powers in the benchmark language

The exponent is a size parameter, so a loop of that many multiplications
has polynomial-logarithmic cost in the applications below. No power table
or auxiliary memory is required.
-/

namespace ThreeSum.LightNatPower

open Light

variable {lim : Limits} {P : Program} {d : ℕ}

def body : Stmt :=
  (Stmt.seq (
  .set 2 (k 1) ) (Stmt.seq (
  .for 3 (v 1) (.set 2 ((Expr.op Op.mul (v 2 ) ( v 0)))) ) (
  .set 0 (v 2)
)))

def time (e : ℕ) : ℕ := 20*e+20

theorem meets {p b e : ℕ} (hp : P[p]? = some body) (μ : ℕ → ℤ)
    (he : (e : ℤ) ≤ lim.word)
    (hpow : ∀ i ≤ e, ((b^i : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [b,e] μ (time e)
      (fun r μ' => r = ((b^e : ℕ) : ℤ) ∧ μ' = μ) := by
  have h1 : (1 : ℤ) ≤ lim.word := by simpa using hpow 0 (Nat.zero_le _)
  apply Meets.of_body hp
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (1 : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for (T := 14*e+6)
    (Q := fun σ => σ = ⟨frame [b,e,(b^e : ℕ),e],μ⟩)
    (fun i σ => σ = ⟨frame [b,e,(b^i : ℕ),i],μ⟩) e 4
    ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?after
  case start =>
    simp [update_frame_setLocal]
  case round =>
    rintro i _ hi _ rfl
    have hfit : (b : ℤ)^(i+1) ≤ lim.word := by exact_mod_cast hpow (i+1) (by omega)
    have hnonneg : (0 : ℤ) ≤ (b : ℤ)^(i+1) := by positivity
    have hmul : (b : ℤ)^i*(b : ℤ) = (b : ℤ)^(i+1) := (pow_succ _ _).symm
    refine Ends.setLast ?_ (hs := by ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmul] <;> omega)) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
    simp [update_frame_setLocal,pow_succ]
  case done =>
    intro σ _ hI
    exact hI
  case bound =>
    rintro i _ hi _ rfl
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ rfl
    have hfit := hpow e le_rfl
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (b^e : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨rfl,rfl⟩

theorem bounded_meets {p b e : ℕ} (hp : P[p]? = some body) (μ : ℕ → ℤ)
    (he : (e : ℤ) ≤ lim.word)
    (hword : (((b+1)^(e+1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [b,e] μ (time e)
      (fun r μ' => r = ((b^e : ℕ) : ℤ) ∧ μ' = μ) := by
  apply meets hp μ he
  intro i hi
  have hbase := Nat.pow_le_pow_left (show b ≤ b+1 by omega) i
  have hexp : (b+1)^i ≤ (b+1)^(e+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hz : ((b^i : ℕ) : ℤ) ≤ (((b+1)^(e+1) : ℕ) : ℤ) := by
    exact_mod_cast hbase.trans hexp
  exact hz.trans hword

def program : Program := [body]

theorem program_meets {b e : ℕ} (μ : ℕ → ℤ)
    (he : (e : ℤ) ≤ lim.word)
    (hpow : ∀ i ≤ e, ((b^i : ℕ) : ℤ) ≤ lim.word) :
    Meets lim program 0 d [b,e] μ (time e)
      (fun r μ' => r = ((b^e : ℕ) : ℤ) ∧ μ' = μ) :=
  meets rfl μ he hpow

end ThreeSum.LightNatPower
end


