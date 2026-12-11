-- Prove2me | Definitions.hex_d9.hex_fb.Def_ThreeSumFull08fix2
-- name    : ThreeSumFull08fix2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T01:06:34.19863+00:00
-- url     : https://prove2.me/theorems/d9fb2a97-a6fa-57c6-a9be-42fb737ffd97
-- title:
--   ThreeSumFull08fix2
-- statement:
--   ThreeSumFull08fix2 following staged handoff wave6/threesum/handoffs/threesum/08fix2/chunk_08fix2.lean. Three-sum full-closure chunk 08fix2 continuing the ThreeSumFull sequence; predecessor ThreeSumFull07fix2 is now published (job e99eddb7 PUBLISHED tid beab5c95-7e14-5a5c-aa1d-a098353428c3, run153 GET-once). Prelude-free (count 0 recomputed run153); imports Def_ThreeSumFull07fix2. Sandbox-validated under Lean v4.33.1 (build_08fix2_cont6.log RESULT exit=0).
-- source:
--   Local v4.33.1 port; see wave6/threesum/handoffs/threesum/08fix2/chunk_08fix2.lean (gate run153).

import Definitions.hex_be.hex_ab.Def_ThreeSumFull07fix2
import Mathlib
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightSubsetEnumerationSetup (from Submission/Submission/ThreeSum/LightSubsetEnumerationSetup.lean) -/

/-!
# A fixed subset-layer enumerator with its own power-table construction

The main theorem has no supplied lookup-table correctness assumption. The
only auxiliary memory is a table of `L+1` powers of two, built once before
the recursive enumeration. The output has exactly `L.choose k` cells.
-/

namespace ThreeSum.LightSubsetEnumerationSetup

open Light ThreeSum.SubsetAddress ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def body (pPowers pEnum : ℕ) : Stmt :=
  (Stmt.seq (
  .call pPowers [v 3,(Expr.op Op.add (v 0 ) ( k 1)),k 2] 4 ) (
  .call pEnum [v 0,v 1,k 0,v 2,v 3] 0
))

def time (L k : ℕ) : ℕ := powTableTime (L+1)+LightSubsetEnumeration.time L k+40

theorem meets {pMain pPowers pEnum : ℕ}
    (hmain : P[pMain]? = some (body pPowers pEnum))
    (hpowers : P[pPowers]? = some powTableBody)
    (henum : P[pEnum]? = some (LightSubsetEnumeration.body pEnum))
    {μ : ℕ → ℤ} {L k dst work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hk : k ≤ L+1) (hdst : dst+L.choose k ≤ work)
    (hd : d+L+1 ≤ lim.depth) :
    Meets lim P pMain d [L,k,dst,work] μ (time L k)
      (fun r μ' => r = (L.choose k : ℤ) ∧
        SegN μ' dst (enumerateLayer L k) ∧ Powers μ' work L ∧
        KeptBut μ μ' work dst (L.choose k)) := by
  have hpositive := LightSubsetEnumeration.work_pos L k
  have htime : 150 ≤ LightSubsetEnumeration.time L k :=
    Nat.mul_le_mul_left 150 hpositive
  have hbase : (2 : ℤ) ≤ lim.word := by
    have hb : (2^1 : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hz : (2 : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ) := by exact_mod_cast hb
    exact hz.trans hword
  apply Meets.of_body hmain
  unfold body time
  have hpow := powTable_meets (d := d+1) (μ := μ) (dst := work)
    (L := L+1) (b := 2) hpowers hw hspace (by
      intro j hj
      have hb : (2^j : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) hj
      have hz : ((2^j : ℕ) : ℤ) ≤ ((2^(L+1) : ℕ) : ℤ) := by exact_mod_cast hb
      exact hz.trans hword)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hpow _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hpow ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, LightSubsetEnumeration.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, LightSubsetEnumeration.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, LightSubsetEnumeration.time] <;> omega)
      on_goal -1 => (rintro _ μ₁ ⟨hpowSeg,hsame₀⟩; try with_unfolding_none refine Ends.skip ?_))
  have hpowSpec := powers_of_segment hpowSeg
  have hcall := LightSubsetEnumeration.meets henum hw hspace hword
    L k 0 dst μ₁ le_rfl hk (by simp) hdst hpowSpec (d+1) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, powTableTime, LightSubsetEnumeration.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [powTableTime, LightSubsetEnumeration.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, powTableTime, LightSubsetEnumeration.time] <;> omega)
      on_goal -1 => (rintro res μ₂ ⟨hres,hseg,hsame₁⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨by simpa using hres,?_,?_,?_⟩
  · simpa [LightSubsetEnumeration.output] using hseg
  · intro i hi
    change μ₂ (work+i) = _
    rw [hsame₁ (work+i) (Or.inr (by omega))]
    exact hpowSpec i hi
  · intro a ha
    exact (hsame₁ a ha.2).trans (hsame₀ a (Or.inl ha.1))

def program : Program := [body 1 2,powTableBody,LightSubsetEnumeration.body 2]

theorem program_meets {μ : ℕ → ℤ} {L k dst work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+(L+1) ≤ lim.space)
    (hword : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hk : k ≤ L+1) (hdst : dst+L.choose k ≤ work)
    (hd : d+L+1 ≤ lim.depth) :
    Meets lim program 0 d [L,k,dst,work] μ (time L k)
      (fun r μ' => r = (L.choose k : ℤ) ∧
        SegN μ' dst (enumerateLayer L k) ∧ Powers μ' work L ∧
        KeptBut μ μ' work dst (L.choose k)) :=
  meets rfl rfl rfl hw hspace hword hk hdst hd

theorem time_bound (L k : ℕ) : time L k ≤ 800*(L+1)*(L.choose k+1) := by
  have h := LightSubsetEnumeration.time_bound L k
  unfold time powTableTime
  nlinarith

end ThreeSum.LightSubsetEnumerationSetup
end

section
/-! unit: Submission.ThreeSum.LightZetaPass (from Submission/Submission/ThreeSum/LightZetaPass.lean) -/

/-!
# A complete coordinate pass over a compact downset

For each stored cardinality the fixed procedure constructs its layer of
masks, then runs the compact-cell update on that layer. Only the compact
downset and polynomial workspace are allocated; the program never visits
all integers below `2^L`. The source table remains unchanged throughout
the pass.
-/

namespace ThreeSum.LightZetaPass

open Light ThreeSum.SubsetAddress ThreeSum.LightZetaCell
open ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def enumBudget (L cut : ℕ) : ℕ := 800*(L+1)*(downsetCap L cut+1)
def batchBudget (L cut : ℕ) : ℕ := 2100*(L+1)^2*(downsetCap L cut+1)
def roundBudget (L cut : ℕ) : ℕ := enumBudget L cut+batchBudget L cut+60

theorem choose_le_cap {L cut j : ℕ} (hcut : cut ≤ L) (hj : j ≤ cut) :
    L.choose j ≤ downsetCap L cut := by
  have ho := layerOffset_mono L (show j+1 ≤ min cut L+1 by omega)
  rw [layerOffset_succ] at ho
  unfold downsetCap
  omega

def roundBody (pEnumSetup pBatch : ℕ) : Stmt :=
  (Stmt.seq (
  .call pEnumSetup [v 0,v 7,v 5,v 6] 8 ) (
  .call pBatch [v 0,v 7,v 8,v 5,v 2,v 3,v 4,v 6] 9
))

/-- Arguments: width, cutoff, coordinate, source, destination,
mask workspace, polynomial workspace. -/
def body (pEnumSetup pBatch : ℕ) : Stmt :=
  .for 7 ((Expr.op Op.add (v 1 ) ( k 1))) (roundBody pEnumSetup pBatch)

def time (L cut : ℕ) : ℕ := (cut+1)*(roundBudget L cut+20)+20

def stageValues {L : ℕ} (μ : ℕ → ℤ) (dst j : ℕ)
    (a : Fin L) (f : Finset (Fin L) → ℤ) (S : Finset (Fin L)) : ℤ :=
  if S.card < j then Subset.zetaStep a f S else μ (dst+subsetRank S)

def Inv {L : ℕ} (μ : ℕ → ℤ) (cut src dst maskBase work : ℕ)
    (a : Fin L) (f : Finset (Fin L) → ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ (n r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [L,cut,a.val,src,dst,maskBase,work,j,n,r],μ'⟩ ∧
    KeptBut μ μ' maskBase dst (downsetCap L cut) ∧
    TableAt μ' dst cut (stageValues μ dst j a f)

theorem meets
    {pMain pEnumSetup pEnum pBatch pCell pSetup pBuild pFill pRow pLinear pPowers pRank pOffset pErase : ℕ}
    (hmain : P[pMain]? = some (body pEnumSetup pBatch))
    (hEnumSetup : P[pEnumSetup]? = some (LightSubsetEnumerationSetup.body pPowers pEnum))
    (hEnum : P[pEnum]? = some (LightSubsetEnumeration.body pEnum))
    (hBatch : P[pBatch]? = some (LightZetaBatch.body pCell))
    (hCell : P[pCell]? = some (LightZetaCell.body pSetup pOffset pErase pRank))
    (C : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some LightSubsetOffset.body)
    (hErase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {L cut src dst maskBase work U d : ℕ}
    (a : Fin L) (f : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hcut : cut ≤ L)
    (hsrc : src+downsetCap L cut ≤ maskBase) (hdst : dst+downsetCap L cut ≤ maskBase)
    (hmasks : maskBase+downsetCap L cut ≤ work)
    (hsep : Apart src (downsetCap L cut) dst (downsetCap L cut))
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : 2*(U : ℤ) ≤ lim.word)
    (hread : TableAt μ src cut f) (hvalues : ∀ T, T.card ≤ cut → |f T| ≤ U)
    (hd : d+L+6 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,a.val,src,dst,maskBase,work] μ (time L cut)
      (fun _ μ' => TableAt μ' dst cut (Subset.zetaStep a f) ∧
        KeptBut μ μ' maskBase dst (downsetCap L cut)) := by
  have hword₀ : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : (2^(L+1) : ℕ) ≤ (L+1)*2^(L+1) := Nat.le_mul_of_pos_left _ (by omega)
    exact (by exact_mod_cast hh : ((2^(L+1) : ℕ) : ℤ) ≤
      (((L+1)*2^(L+1) : ℕ) : ℤ)).trans hword
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ cut src dst maskBase work a f)
    (cut+1) (roundBudget L cut) ?start ?round ?done ?bound
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,0,μ,?_,SameOn.refl,?_⟩
    · simp [update_frame_setLocal]
      change frame [(L : ℤ),cut,a.val,src,dst,maskBase,work,0] =
        frame ([(L : ℤ),cut,a.val,src,dst,maskBase,work,0] ++ [0,0])
      exact (frame_append_zeros _ 2).symm
    · intro S hS
      simp [stageValues]
  case round =>
    rintro j _ hj _ ⟨n,r,μ',rfl,hkept,hout⟩
    have hjcut : j ≤ cut := by omega
    have hchoose := choose_le_cap hcut hjcut
    have hsource : TableAt μ' src cut f := by
      intro T hT
      have hr := subsetRank_lt hT
      exact (hkept _ ⟨by omega,by omega⟩).trans (hread T hT)
    have hen := LightSubsetEnumerationSetup.meets (d := d+1) hEnumSetup C.powers hEnum
      (μ := μ') (L := L) (k := j) (dst := maskBase) (work := work)
      hw (by omega) hword₀ (by omega) (by omega) (by omega)
    have hentime : LightSubsetEnumerationSetup.time L j ≤ enumBudget L cut := by
      exact (LightSubsetEnumerationSetup.time_bound L j).trans
        (Nat.mul_le_mul_left (800*(L+1)) (Nat.succ_le_succ hchoose))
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
    have hsource₁ : TableAt μ₁ src cut f := by
      intro T hT
      have hr := subsetRank_lt hT
      exact (henkept _ ⟨by omega,Or.inl (by omega)⟩).trans (hsource T hT)
    have hb := LightZetaBatch.meets (d := d+1) hBatch hCell C hOffset hErase
      (enumerateLayer L j) a f hw (by omega) (by omega)
      (by rw [enumerateLayer_length]; omega) hsep
      (Or.inr hdst) hspace hword hvalueWord hsource₁ hvalues hseg
      (fun m hm => (mem_enumerateLayer L j m).mp hm) hjcut (by omega)
    have hbtime : LightZetaBatch.time L (enumerateLayer L j).length ≤ batchBudget L cut := by
      rw [enumerateLayer_length]
      exact (LightZetaBatch.time_bound L (L.choose j)).trans
        (Nat.mul_le_mul_left (2100*(L+1)^2) (Nat.succ_le_succ hchoose))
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
      rw [LightZetaBatch.values_layer] at hn
      have hbefore : μ₁ (dst+subsetRank T) = μ' (dst+subsetRank T) :=
        henkept _ ⟨by omega,Or.inl (by omega)⟩
      by_cases heq : T.card = j
      · have hlt : T.card < j+1 := by omega
        simpa only [stageValues,heq,ite_true,show j < j+1 by omega] using hn
      · rw [if_neg heq,hbefore,hout T hT] at hn
        have hlt : T.card < j+1 ↔ T.card < j := by omega
        simpa only [stageValues,hlt] using hn
  case done =>
    rintro _ _ ⟨n,r,μ',rfl,hkept,hout⟩
    refine ⟨?_,hkept⟩
    intro T hT
    simpa only [stageValues,show T.card < cut+1 by omega,ite_true] using hout T hT
  case bound =>
    rintro j _ hj _ ⟨n,r,μ',rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program :=
  [body 1 2,LightSubsetEnumerationSetup.body 9 13,LightZetaBatch.body 3,
    LightZetaCell.body 4 11 12 10,LightSubsetSetup.body 5 9 10,
    buildBody 6 7,fillBody,rowBody 8,LightArray.linearBody,powTableBody,
    rankBody 10,LightSubsetOffset.body,LightMaskErase.body 12,LightSubsetEnumeration.body 13]

theorem program_procs : LightSubsetSetup.Procs program 4 5 6 7 8 9 10 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {L cut src dst maskBase work U d : ℕ}
    (a : Fin L) (f : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hsrc : src+downsetCap L cut ≤ maskBase) (hdst : dst+downsetCap L cut ≤ maskBase)
    (hmasks : maskBase+downsetCap L cut ≤ work)
    (hsep : Apart src (downsetCap L cut) dst (downsetCap L cut))
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : 2*(U : ℤ) ≤ lim.word)
    (hread : TableAt μ src cut f) (hvalues : ∀ T, T.card ≤ cut → |f T| ≤ U)
    (hd : d+L+6 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,a.val,src,dst,maskBase,work] μ (time L cut)
      (fun _ μ' => TableAt μ' dst cut (Subset.zetaStep a f) ∧
        KeptBut μ μ' maskBase dst (downsetCap L cut)) :=
  meets rfl rfl rfl rfl rfl program_procs rfl rfl a f hw hcut hsrc hdst hmasks hsep
    hspace hword hvalueWord hread hvalues hd

theorem time_bound {L cut : ℕ} (hcut : cut ≤ L) :
    time L cut ≤ 4000*(L+1)^3*(downsetCap L cut+1) := by
  have hp : 1 ≤ (L+1)^2*(downsetCap L cut+1) := by
    have hh : 0 < (L+1)^2*(downsetCap L cut+1) := by positivity
    omega
  have hlin : L+1 ≤ (L+1)^2 := by nlinarith
  have hsmall := Nat.mul_le_mul_right (downsetCap L cut+1) hlin
  have hb : roundBudget L cut+20 ≤ 3000*((L+1)^2*(downsetCap L cut+1)) := by
    unfold roundBudget enumBudget batchBudget
    nlinarith
  have hm := Nat.mul_le_mul_left (cut+1) hb
  have hc := Nat.mul_le_mul_right (3000*((L+1)^2*(downsetCap L cut+1)))
    (Nat.succ_le_succ hcut)
  have hp₃ : 1 ≤ (L+1)^3*(downsetCap L cut+1) := by
    have hh : 0 < (L+1)^3*(downsetCap L cut+1) := by positivity
    omega
  unfold time
  calc
    _ ≤ (L+1)*(3000*((L+1)^2*(downsetCap L cut+1)))+20 :=
      Nat.add_le_add_right (hm.trans hc) 20
    _ = 3000*((L+1)^3*(downsetCap L cut+1))+20 := by ring
    _ ≤ 4000*((L+1)^3*(downsetCap L cut+1)) := by omega
    _ = _ := by ring

end ThreeSum.LightZetaPass
end

section
/-! unit: Submission.ThreeSum.LightDownsetSize (from Submission/Submission/ThreeSum/LightDownsetSize.lean) -/

/-!
# Computing the compact downset size

The program builds a Pascal table, scans all preceding layers, and adds
the final binomial coefficient. The table stride used by the transform
is therefore computed by an actual fixed program.
-/

namespace ThreeSum.LightDownsetSize

open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

/-- Arguments: width, cutoff, polynomial scratch base. -/
def body (pSetup pOffset : ℕ) : Stmt :=
  (Stmt.seq (
  .call pSetup [v 0,k 0,k 0,v 2] 3 ) (Stmt.seq (
  .call pOffset [v 2,v 0,v 1,v 0] 4 ) (
  .set 0 ((Expr.op Op.add (v 4 ) ( M ((Expr.op Op.add (Expr.op Op.add (v 2 ) ( (Expr.op Op.mul (v 0 ) ( ((Expr.op Op.add (v 0 ) ( k 1))))) )) ( v 1))))))
)))

def time (L : ℕ) : ℕ := LightSubsetSetup.time L+LightSubsetOffset.time L+60

theorem cap_eq {L cut : ℕ} (hcut : cut ≤ L) :
    downsetCap L cut = layerOffset L cut+L.choose cut := by
  simp only [downsetCap,Nat.min_eq_left hcut,layerOffset_succ]

theorem meets {pMain pSetup pBuild pFill pRow pLinear pPowers pRank pOffset : ℕ}
    (hmain : P[pMain]? = some (body pSetup pOffset))
    (C : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some LightSubsetOffset.body)
    {μ : ℕ → ℤ} {L cut work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cut ≤ L) (hd : d+L+4 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,work] μ (time L)
      (fun r μ' => r = (downsetCap L cut : ℤ) ∧ Kept μ μ' work) := by
  have hword₀ : ((2^(L+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : (2^(L+1) : ℕ) ≤ (L+1)*2^(L+1) := Nat.le_mul_of_pos_left _ (by omega)
    exact (by exact_mod_cast hh : ((2^(L+1) : ℕ) : ℤ) ≤
      (((L+1)*2^(L+1) : ℕ) : ℤ)).trans hword
  have hpow : (2^L : ℕ) ≤ 2^(L+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsmall := LightSubsetOffset.layerOffset_bound L cut
  have hchoose := Nat.choose_le_two_pow L cut
  have hprod := Nat.mul_le_mul hcut hpow
  have hbound : downsetCap L cut ≤ (L+1)*2^(L+1) := by
    rw [cap_eq hcut]
    nlinarith
  have hboundZ : (downsetCap L cut : ℤ) ≤ lim.word :=
    (by exact_mod_cast hbound : (downsetCap L cut : ℤ) ≤
      (((L+1)*2^(L+1) : ℕ) : ℤ)).trans hword
  have hcast : (L : ℤ)*((L : ℤ)+1) = ((L*(L+1) : ℕ) : ℤ) := by push_cast; rfl
  apply Meets.of_body hmain
  unfold body time
  have hs := LightSubsetSetup.meets (d := d+1) (μ := μ) (L := L) (k := 0) (m := 0)
    C hw hspace hword₀ (by simp) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
      on_goal -1 => (rintro _ μ₁ ⟨_,hTable,_,hKept⟩; try with_unfolding_none refine Ends.skip ?_))
  have ho := LightSubsetOffset.meets (d := d+1) hOffset μ₁ hw (by omega) hword hTable le_rfl hcut
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (ho _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen ho ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
      on_goal -1 => (rintro off μ₂ ⟨hoff,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
  subst μ₂
  have hread := hTable L le_rfl cut hcut
  have hcell := cell_offset_lt (show L ≤ L from le_rfl) hcut
  have haddr : ((work : ℤ)+(L : ℤ)*((L : ℤ)+1)+(cut : ℤ)).toNat = work+L*(L+1)+cut := by
    have hh : (work : ℤ)+(L : ℤ)*((L : ℤ)+1)+(cut : ℤ) = ((work+L*(L+1)+cut : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [hh,Int.toNat_natCast]
  have hreadZ : μ₁ (((work : ℤ)+(L : ℤ)*((L : ℤ)+1)+(cut : ℤ)).toNat) = (L.choose cut : ℤ) := by
    rw [haddr,hread]
  have hsum : (layerOffset L cut : ℤ)+(L.choose cut : ℤ) = (downsetCap L cut : ℤ) := by
    rw [cap_eq hcut,Nat.cast_add]
  have hn₁ : (0 : ℤ) ≤ layerOffset L cut := Int.natCast_nonneg _
  have hn₂ : (0 : ℤ) ≤ L.choose cut := Int.natCast_nonneg _
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (downsetCap L cut : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hoff, hreadZ, hsum, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime, ]; first | omega | (ring_nf; omega)) | omega | (simp [hoff, hreadZ, hsum, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hoff, hreadZ, hsum, LightSubsetSetup.time, LightSubsetOffset.time, buildTime, rowTime, LightArray.linearTime, powTableTime, rankTime] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  exact ⟨by simp,hKept⟩

def program : Program :=
  [body 1 8,LightSubsetSetup.body 2 6 7,buildBody 3 4,fillBody,rowBody 5,
    LightArray.linearBody,powTableBody,rankBody 7,LightSubsetOffset.body]

theorem program_procs : LightSubsetSetup.Procs program 1 2 3 4 5 6 7 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {L cut work d : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cut ≤ L) (hd : d+L+4 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,work] μ (time L)
      (fun r μ' => r = (downsetCap L cut : ℤ) ∧ Kept μ μ' work) :=
  meets rfl program_procs rfl hw hspace hword hcut hd

theorem time_bound (L : ℕ) : time L ≤ 1400*(L+1)^2 := by
  have hh := LightSubsetSetup.time_bound L
  have hp : 1 ≤ (L+1)^2 := Nat.one_le_pow' 2 L
  unfold time LightSubsetOffset.time
  nlinarith

end ThreeSum.LightDownsetSize
end

section
/-! unit: Submission.ThreeSum.LightZetaStages (from Submission/Submission/ThreeSum/LightZetaStages.lean) -/

/-!
# Building and retaining every compact suffix-zeta stage

The fixed program computes the compact table stride, then makes one
coordinate pass per bit. All earlier stages remain available for forced
prefix queries. Its workspace is `(L+2)*downsetCap + O(L^2)`, and its
time is a polynomial in `L` times `downsetCap`. Intermediate word bounds
are derived from the original table values.
-/

namespace ThreeSum.LightZetaStages

open Light ThreeSum.SubsetAddress ThreeSum.SubsetStages ThreeSum.LightZetaCell
open ThreeSum.LightPascal ThreeSum.LightSubsetAddress

variable {lim : Limits} {P : Program}

def stageBase (base cap j : ℕ) : ℕ := base+j*cap

def StoredThrough {L : ℕ} (μ : ℕ → ℤ) (base cut : ℕ)
    (f : Finset (Fin L) → ℤ) (j : ℕ) : Prop :=
  ∀ i ≤ j, TableAt μ (stageBase base (downsetCap L cut) i) cut (stageValue f i)

def roundBody (pPass : ℕ) : Stmt :=
  .call pPass [v 0,v 1,(Expr.op Op.sub (Expr.op Op.sub (v 0 ) ( k 1 )) ( v 6)),
    (Expr.op Op.add (
    v 2 ) ( (Expr.op Op.mul (v 6 ) ( v 5)))),(Expr.op Op.add (v 2 ) ( (Expr.op Op.mul (((Expr.op Op.add (v 6 ) ( k 1))) ) ( v 5)))),v 3,v 4] 7

/-- Arguments: width, cutoff, base of all stage tables,
mask workspace, polynomial workspace. Stage zero initially holds `f`. -/
def body (pSize pPass : ℕ) : Stmt :=
  (Stmt.seq (
  .call pSize [v 0,v 1,v 4] 5 ) (
  .for 6 (v 0) (roundBody pPass)
))

def time (L cut : ℕ) : ℕ :=
  LightDownsetSize.time L+L*(LightZetaPass.time L cut+80)+80

def Inv {L : ℕ} (μ : ℕ → ℤ) (cut base maskBase work : ℕ)
    (f : Finset (Fin L) → ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [L,cut,base,maskBase,work,downsetCap L cut,j,r],μ'⟩ ∧
    StoredThrough μ' base cut f j ∧
    KeptBut μ μ' maskBase base ((L+1)*downsetCap L cut)

theorem meets
    {pMain pSize pPass pEnumSetup pEnum pBatch pCell pSetup pBuild pFill pRow pLinear pPowers pRank pOffset pErase : ℕ}
    (hmain : P[pMain]? = some (body pSize pPass))
    (hSize : P[pSize]? = some (LightDownsetSize.body pSetup pOffset))
    (hPass : P[pPass]? = some (LightZetaPass.body pEnumSetup pBatch))
    (hEnumSetup : P[pEnumSetup]? = some (LightSubsetEnumerationSetup.body pPowers pEnum))
    (hEnum : P[pEnum]? = some (LightSubsetEnumeration.body pEnum))
    (hBatch : P[pBatch]? = some (LightZetaBatch.body pCell))
    (hCell : P[pCell]? = some (LightZetaCell.body pSetup pOffset pErase pRank))
    (C : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank)
    (hOffset : P[pOffset]? = some LightSubsetOffset.body)
    (hErase : P[pErase]? = some (LightMaskErase.body pErase))
    {μ : ℕ → ℤ} {L cut base maskBase work U d : ℕ}
    (f : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ maskBase)
    (hmasks : maskBase+downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^L*U : ℕ) : ℤ) ≤ lim.word)
    (hread : TableAt μ base cut f) (hvalues : ∀ T, T.card ≤ cut → |f T| ≤ U)
    (hd : d+L+7 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,base,maskBase,work] μ (time L cut)
      (fun _ μ' => StoredThrough μ' base cut f L ∧
        KeptBut μ μ' maskBase base ((L+1)*downsetCap L cut)) := by
  have hstage (i : ℕ) (hi : i ≤ L) :
      stageBase base (downsetCap L cut) i+downsetCap L cut ≤ maskBase := by
    have hm := Nat.mul_le_mul_right (downsetCap L cut) (Nat.succ_le_succ hi)
    unfold stageBase
    simp only [Nat.succ_mul,Nat.add_mul,Nat.one_mul] at hm hdata
    omega
  have hfirst := hstage 0 (by omega)
  simp only [stageBase,Nat.zero_mul,Nat.add_zero] at hfirst
  apply Meets.of_body hmain
  unfold body time
  have hs := LightDownsetSize.meets (d := d+1) (μ := μ)
    hSize C hOffset hw hspace hword hcut (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetSize.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetSize.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightDownsetSize.time] <;> omega)
      on_goal -1 => (rintro cap μ₁ ⟨hcap,hsizeKept⟩; try with_unfolding_none refine Ends.skip ?_))
  subst cap
  refine Ends.for (Inv μ cut base maskBase work f) L
    (LightZetaPass.time L cut+50) ?start ?round ?done ?bound
    (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightDownsetSize.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightDownsetSize.time] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,μ₁,?_,?_,?_⟩
    · simp [update_frame_setLocal]
      change frame [(L : ℤ),cut,base,maskBase,work,downsetCap L cut,0] =
        frame ([(L : ℤ),cut,base,maskBase,work,downsetCap L cut,0] ++ [0])
      exact (frame_append_zeros _ 1).symm
    · intro i hi
      have he : i = 0 := by omega
      subst i
      intro S hS
      have hr := subsetRank_lt hS
      simpa only [stageBase,Nat.zero_mul,Nat.add_zero,stageValue_zero] using
        (hsizeKept _ (by omega)).trans (hread S hS)
    · intro i hi
      exact hsizeKept i (by omega)
  case round =>
    rintro j _ hj _ ⟨r,μ',rfl,hstored,hkept⟩
    have hsource := hstored j le_rfl
    have hsrc := hstage j (by omega)
    have hdst := hstage (j+1) (by omega)
    have hsep : Apart (stageBase base (downsetCap L cut) j) (downsetCap L cut)
        (stageBase base (downsetCap L cut) (j+1)) (downsetCap L cut) := by
      left
      simp [stageBase,Nat.add_mul,Nat.add_assoc]
    have hcurrentValues := stageValue_abs_le f hvalues j (Nat.le_of_lt hj)
    have hvalue : 2*(((2^j*U : ℕ) : ℤ)) ≤ lim.word := by
      have hp : (2^(j+1) : ℕ) ≤ 2^L := Nat.pow_le_pow_right (by decide) (by omega)
      have hu := Nat.mul_le_mul_right U hp
      have he : 2*(2^j*U) = 2^(j+1)*U := by rw [pow_succ]; ring
      have hh : (2*(2^j*U) : ℕ) ≤ 2^L*U := by rw [he]; exact hu
      exact (by exact_mod_cast hh : 2*(((2^j*U : ℕ) : ℤ)) ≤ ((2^L*U : ℕ) : ℤ)).trans hvalueWord
    have hc := LightZetaPass.meets (d := d+1) hPass hEnumSetup hEnum hBatch hCell
      C hOffset hErase (nextCoord j hj) (stageValue f j)
      hw hcut hsrc hdst hmasks hsep hspace hword hvalue hsource hcurrentValues (by omega)
    have hcoord : (L : ℤ)-1-(j : ℤ) = ((nextCoord j hj).val : ℤ) := by
      simp only [nextCoord]
      omega
    have hsrcCast : (base : ℤ)+(j : ℤ)*(downsetCap L cut : ℤ) =
        (stageBase base (downsetCap L cut) j : ℤ) := by
      simp [stageBase]
    have hdstCast : (base : ℤ)+((j : ℤ)+1)*(downsetCap L cut : ℤ) =
        (stageBase base (downsetCap L cut) (j+1) : ℤ) := by
      simp [stageBase]
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcoord, hsrcCast, hdstCast, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcoord, hsrcCast, hdstCast] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcoord, hsrcCast, hdstCast] <;> omega)
      on_goal -1 => (rintro res μ₂ ⟨hnew,hpassKept⟩; try with_unfolding_none refine Ends.skip ?_))
    refine ⟨by simp,res,μ₂,?_,?_,?_⟩
    · simp [update_frame_setLocal]
    · intro i hi
      by_cases heq : i = j+1
      · subst i
        simpa only [stageValue_succ f hj] using hnew
      · have hij : i ≤ j := by omega
        have himul := Nat.mul_le_mul_right (downsetCap L cut) hij
        intro S hS
        have hr := subsetRank_lt hS
        have hbefore : stageBase base (downsetCap L cut) i+subsetRank S <
            stageBase base (downsetCap L cut) (j+1) := by
          unfold stageBase
          simp only [Nat.add_mul,Nat.one_mul]
          omega
        have hiend := hstage i (by omega)
        exact (hpassKept _ ⟨by omega,Or.inl hbefore⟩).trans (hstored i hij S hS)
    · intro i hi
      have hnextLow : base ≤ stageBase base (downsetCap L cut) (j+1) := by
        unfold stageBase
        omega
      have hnextHigh := hstage (j+1) (by omega)
      have hmul := Nat.mul_le_mul_right (downsetCap L cut) (show j+2 ≤ L+1 by omega)
      have hnextEnd : stageBase base (downsetCap L cut) (j+1)+downsetCap L cut ≤
          base+(L+1)*downsetCap L cut := by
        unfold stageBase
        simp only [Nat.add_mul,Nat.one_mul] at hmul ⊢
        omega
      exact (hpassKept i ⟨hi.1,by omega⟩).trans (hkept i hi)
  case done =>
    rintro _ _ ⟨r,μ',rfl,hstored,hkept⟩
    exact ⟨hstored,hkept⟩
  case bound =>
    rintro j _ hj _ ⟨r,μ',rfl,_,_⟩
    ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)

def program : Program :=
  [body 1 2,LightDownsetSize.body 6 13,LightZetaPass.body 3 4,
    LightSubsetEnumerationSetup.body 11 15,LightZetaBatch.body 5,
    LightZetaCell.body 6 13 14 12,LightSubsetSetup.body 7 11 12,
    buildBody 8 9,fillBody,rowBody 10,LightArray.linearBody,powTableBody,
    rankBody 12,LightSubsetOffset.body,LightMaskErase.body 14,LightSubsetEnumeration.body 15]

theorem program_procs : LightSubsetSetup.Procs program 6 7 8 9 10 11 12 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem program_meets {μ : ℕ → ℤ} {L cut base maskBase work U d : ℕ}
    (f : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ maskBase)
    (hmasks : maskBase+downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^L*U : ℕ) : ℤ) ≤ lim.word)
    (hread : TableAt μ base cut f) (hvalues : ∀ T, T.card ≤ cut → |f T| ≤ U)
    (hd : d+L+7 ≤ lim.depth) :
    Meets lim program 0 d [L,cut,base,maskBase,work] μ (time L cut)
      (fun _ μ' => StoredThrough μ' base cut f L ∧
        KeptBut μ μ' maskBase base ((L+1)*downsetCap L cut)) :=
  meets rfl rfl rfl rfl rfl rfl rfl program_procs rfl rfl f hw hcut hdata hmasks
    hspace hword hvalueWord hread hvalues hd

theorem stored_zeta {μ : ℕ → ℤ} {L cut base : ℕ} {f : Finset (Fin L) → ℤ}
    (h : StoredThrough μ base cut f L) :
    TableAt μ (stageBase base (downsetCap L cut) L) cut (Subset.zeta f) := by
  simpa only [stageValue_all] using h L le_rfl

theorem stored_forced_lookup {μ : ℕ → ℤ} {L cut base j : ℕ}
    {f : Finset (Fin L) → ℤ} (h : StoredThrough μ base cut f L) (hj : j ≤ L)
    (pre tail : Finset (Fin L)) (hp : Disjoint pre (suffix L j)) (ht : tail ⊆ suffix L j)
    (hcut : (pre ∪ tail).card ≤ cut) :
    μ (stageBase base (downsetCap L cut) j+subsetRank (pre ∪ tail)) =
      ∑ x ∈ tail.powerset, f (pre ∪ x) := by
  rw [h j hj (pre ∪ tail) hcut]
  exact stageValue_forced_prefix f j pre tail hp ht

theorem time_bound {L cut : ℕ} (hcut : cut ≤ L) :
    time L cut ≤ 6000*(L+1)^4*(downsetCap L cut+1) := by
  have hc := LightZetaPass.time_bound hcut
  have hs := LightDownsetSize.time_bound L
  have hmul := Nat.mul_le_mul_left L hc
  have hpow₂ : (L+1)^2 ≤ (L+1)^4 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow₄ : 1 ≤ (L+1)^4 := Nat.one_le_pow' 4 L
  have hlarge : (L+1)^4 ≤ (L+1)^4*(downsetCap L cut+1) := by
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hlin : L+1 ≤ (L+1)^4 := by
    have hh := Nat.pow_le_pow_right (show 1 ≤ L+1 by omega) (show 1 ≤ 4 by omega)
    simpa using hh
  have hlarge : (L+1)*((L+1)^3*(downsetCap L cut+1)) = (L+1)^4*(downsetCap L cut+1) := by ring
  have htrans : L*(4000*(L+1)^3*(downsetCap L cut+1)) ≤
      4000*((L+1)^4*(downsetCap L cut+1)) := by
    have hh := Nat.mul_le_mul_right (4000*(L+1)^3*(downsetCap L cut+1))
      (show L ≤ L+1 by omega)
    nlinarith [hlarge]
  unfold time
  nlinarith

end ThreeSum.LightZetaStages
end

section
/-! unit: Submission.ThreeSum.LightSourceStages (from Submission/Submission/ThreeSum/LightSourceStages.lean) -/

/-!
# Original-input histogram construction followed by all suffix zeta stages

This fixed program constructs a trimmed source table from the physical input
array, then feeds that exact table into the existing costed suffix transform.
The rank/enumeration proof connects the sequential source writes to the
compact addresses. No initially populated source or zeta table is assumed.
-/

namespace ThreeSum.LightSourceStages

open Light SubsetAddress LightSubsetAddress LightPascal LightZetaCell

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

/-- This record identifies literal bodies of the existing zeta program;
it contains no execution or semantic assumptions. -/
structure ZetaProcs (P : Program) (pMain : ℕ) where
  pSize : ℕ
  pPass : ℕ
  pEnumSetup : ℕ
  pEnum : ℕ
  pBatch : ℕ
  pCell : ℕ
  pSetup : ℕ
  pBuild : ℕ
  pFill : ℕ
  pRow : ℕ
  pLinear : ℕ
  pPowers : ℕ
  pRank : ℕ
  pOffset : ℕ
  pErase : ℕ
  main : P[pMain]? = some (LightZetaStages.body pSize pPass)
  size : P[pSize]? = some (LightDownsetSize.body pSetup pOffset)
  pass : P[pPass]? = some (LightZetaPass.body pEnumSetup pBatch)
  enumSetup : P[pEnumSetup]? = some (LightSubsetEnumerationSetup.body pPowers pEnum)
  enumeration : P[pEnum]? = some (LightSubsetEnumeration.body pEnum)
  batch : P[pBatch]? = some (LightZetaBatch.body pCell)
  cell : P[pCell]? = some (LightZetaCell.body pSetup pOffset pErase pRank)
  setup : LightSubsetSetup.Procs P pSetup pBuild pFill pRow pLinear pPowers pRank
  offset : P[pOffset]? = some LightSubsetOffset.body
  erase : P[pErase]? = some (LightMaskErase.body pErase)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ZetaProcs.meets {pMain : ℕ} (C : ZetaProcs P pMain)
    {μ : ℕ → ℤ} {L cut base maskBase work U : ℕ} (f : Finset (Fin L) → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hcut : cut ≤ L)
    (hdata : base+(L+1)*downsetCap L cut ≤ maskBase)
    (hmasks : maskBase+downsetCap L cut ≤ work)
    (hspace : work+tableSize L+(L+1) ≤ lim.space)
    (hword : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word)
    (hvalueWord : ((2^L*U : ℕ) : ℤ) ≤ lim.word)
    (hread : TableAt μ base cut f) (hvalues : ∀ T, T.card ≤ cut → |f T| ≤ U)
    (hd : d+L+7 ≤ lim.depth) :
    Meets lim P pMain d [L,cut,base,maskBase,work] μ (LightZetaStages.time L cut)
      (fun _ ν => LightZetaStages.StoredThrough ν base cut f L ∧
        KeptBut μ ν maskBase base ((L+1)*downsetCap L cut)) :=
  LightZetaStages.meets C.main C.size C.pass C.enumSetup C.enumeration C.batch C.cell
    C.setup C.offset C.erase f hw hcut hdata hmasks hspace hword hvalueWord hread hvalues hd

def source {L : ℕ} (μ : ℕ → ℤ) (src N p m : ℕ) (shift : ℤ)
    (endpoint : Finset (Fin L) → ℤ) (flag : Finset (Fin L) → ℕ)
    (S : Finset (Fin L)) : ℤ :=
  ((if flag S = 1 then
    LightHistogram.count (fun j => LightSourceResidues.key p m shift (μ (src+j)))
      (LightResidues.residue m 1 (endpoint S)) N else 0 : ℕ) : ℤ)

theorem source_abs_le {L : ℕ} (μ : ℕ → ℤ) (src N p m : ℕ) (shift : ℤ)
    (endpoint : Finset (Fin L) → ℤ) (flag : Finset (Fin L) → ℕ)
    (S : Finset (Fin L)) : |source μ src N p m shift endpoint flag S| ≤ (N : ℤ) := by
  unfold source
  rw [Int.abs_natCast]
  apply Int.ofNat_le.mpr
  split
  · exact LightHistogram.count_le ..
  · omega

/-- Arguments: original input/count, raw/flag arrays, both moduli, histogram,
base of stored stages, key scratch, shared work, signed carry, width, cutoff,
mask scratch, and exact mask count returned by the enumeration stage. -/
def body (pSource pZeta : ℕ) : Stmt :=
  (Stmt.seq (
  .call pSource [v 0,v 1,v 2,v 3,v 14,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 15 ) (
  .call pZeta [v 11,v 12,v 7,v 13,v 9] 15
))

def time (N L cut p m U D E : ℕ) : ℕ :=
  LightSourceBuild.time N (downsetCap L cut) p m U D E+LightZetaStages.time L cut+100

def space (work L p U D E : ℕ) : ℕ :=
  max (LightSourceBuild.space work p U D E) (work+tableSize L+(L+1))

def word (N L p m U D E : ℕ) : ℕ :=
  LightSourceBuild.word p m U D E+(L+1)*2^(L+1)+2^L*N

structure Procs (P : Program) (pMain : ℕ) where
  pSource : ℕ
  pZeta : ℕ
  sourceProcs : LightSourceBuild.Procs P pSource
  zeta : ZetaProcs P pZeta
  main : P[pMain]? = some (body pSource pZeta)

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {src N raw flags p m hist base codes work L cut maskBase U D E : ℕ} {shift : ℤ}
    (endpoint : Finset (Fin L) → ℤ) (flag : Finset (Fin L) → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+L+8 ≤ lim.depth)
    (hp : 0 < p) (hm : 0 < m) (hcut : cut ≤ L)
    (hsrc : src+N ≤ hist)
    (hraw : raw+downsetCap L cut ≤ hist) (hflags : flags+downsetCap L cut ≤ hist)
    (hhist : hist+m ≤ base) (hdata : base+(L+1)*downsetCap L cut ≤ maskBase)
    (hmasks : maskBase+downsetCap L cut ≤ codes) (hcodes : codes+N ≤ work)
    (hspace : space work L p U D E ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ)) (hword : (word N L p m U D E : ℤ) ≤ lim.word)
    (hvalues : ∀ i < N, |μ (src+i)| ≤ (U : ℤ))
    (hrawRead : ∀ i < downsetCap L cut,
      μ (raw+i) = endpoint (SourceTableLayout.setAt L cut i))
    (hrawBound : ∀ S, S.card ≤ cut → |endpoint S| ≤ (E : ℤ))
    (hflagRead : ∀ i < downsetCap L cut,
      μ (flags+i) = (flag (SourceTableLayout.setAt L cut i) : ℤ))
    (hflagBound : ∀ S, S.card ≤ cut → flag S ≤ 1) :
    Meets lim P pMain d [src,N,raw,flags,p,m,hist,base,codes,work,shift,L,cut,maskBase,downsetCap L cut]
      μ (time N L cut p m U D E) (fun _ ν =>
        LightZetaStages.StoredThrough ν base cut (source μ src N p m shift endpoint flag) L ∧
        (∀ r < m, ν (hist+r) = (LightHistogram.count
          (fun j => LightSourceResidues.key p m shift (μ (src+j))) r N : ℤ)) ∧
        Kept μ ν hist) := by
  have hsSource : LightSourceBuild.space work p U D E ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hsZeta : work+tableSize L+(L+1) ≤ lim.space := (le_max_right _ _).trans hspace
  have hwSource : (LightSourceBuild.word p m U D E : ℤ) ≤ lim.word := by
    have hh : LightSourceBuild.word p m U D E ≤ word N L p m U D E := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hwZeta : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : (L+1)*2^(L+1) ≤ word N L p m U D E := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hwValues : ((2^L*N : ℕ) : ℤ) ≤ lim.word := by
    have hh : 2^L*N ≤ word N L p m U D E := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hcap : downsetCap L cut ≤ (L+1)*downsetCap L cut := Nat.le_mul_of_pos_left _ (by omega)
  apply Meets.of_body C.main
  unfold body time
  have hs := C.sourceProcs.meets (d := d+1) (μ := μ) (src := src) (N := N)
    (raw := raw) (flags := flags) (n := downsetCap L cut) (p := p) (m := m)
    (hist := hist) (dst := base) (codes := codes) (work := work) (U := U) (D := D) (E := E)
    (shift := shift) (fun i => endpoint (SourceTableLayout.setAt L cut i))
    (fun i => flag (SourceTableLayout.setAt L cut i)) hw (by omega) hp hm
    hsrc hraw hflags hhist (by omega) hcodes hsSource hshift hwSource hvalues hrawRead
    (fun i hi => hrawBound _ (SourceTableLayout.setAt_card hi)) hflagRead
    (fun i hi => hflagBound _ (SourceTableLayout.setAt_card hi))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hs _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hs ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceBuild.time, LightSourceHistogram.time, LightSourceResidues.time, LightSourceGather.time, LightZetaStages.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceBuild.time, LightSourceHistogram.time, LightSourceResidues.time, LightSourceGather.time, LightZetaStages.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceBuild.time, LightSourceHistogram.time, LightSourceResidues.time, LightSourceGather.time, LightZetaStages.time] <;> omega)
      on_goal -1 => (rintro r ν₁ ⟨out,counts,kept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have htable : TableAt ν₁ base cut (source μ src N p m shift endpoint flag) := by
    apply SourceTableLayout.tableAt_of_setAt
    exact out
  have hz := C.zeta.meets (d := d+1) (μ := ν₁) (L := L) (cut := cut)
    (base := base) (maskBase := maskBase) (work := work) (U := N)
    (source μ src N p m shift endpoint flag) hw hcut hdata (by omega) hsZeta hwZeta hwValues
    htable (fun S _ => source_abs_le μ src N p m shift endpoint flag S) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hz _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hz ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceBuild.time, LightSourceHistogram.time, LightSourceResidues.time, LightSourceGather.time, LightZetaStages.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceBuild.time, LightSourceHistogram.time, LightSourceResidues.time, LightSourceGather.time, LightZetaStages.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceBuild.time, LightSourceHistogram.time, LightSourceResidues.time, LightSourceGather.time, LightZetaStages.time] <;> omega)
      on_goal -1 => (rintro r ν₂ ⟨stored,kept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨stored,?_,?_⟩
  · intro r hr
    exact (kept₂ _ ⟨by omega,Or.inl (by omega)⟩).trans (counts r hr)
  · intro a ha
    exact (kept₂ a ⟨by omega,Or.inl (by omega)⟩).trans (kept₁ a ha)

def program : Program :=
  [body 1 8,LightSourceBuild.body 2 7,LightSourceHistogram.body 3 5,LightSourceResidues.body 4,
    emodBody,LightHistogram.histogramBody 6,fillBody,LightSourceGather.body 4,
    LightZetaStages.body 9 10,LightDownsetSize.body 14 21,LightZetaPass.body 11 12,
    LightSubsetEnumerationSetup.body 19 23,LightZetaBatch.body 13,
    LightZetaCell.body 14 21 22 20,LightSubsetSetup.body 15 19 20,
    buildBody 16 17,fillBody,rowBody 18,LightArray.linearBody,powTableBody,
    rankBody 20,LightSubsetOffset.body,LightMaskErase.body 22,LightSubsetEnumeration.body 23]

def programProcs : Procs program 0 :=
  ⟨1,8,⟨2,7,⟨3,4,5,6,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,
    ⟨9,10,11,23,12,13,14,15,16,17,18,19,20,21,22,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl⟩

theorem time_bound {N L cut p m U D E : ℕ} (hcut : cut ≤ L) :
    time N L cut p m U D E ≤
      278*N*(Nat.log 2 (U+1)+Nat.log 2 (p+D+1)+1)+
      157*downsetCap L cut*(Nat.log 2 (E+1)+1)+13*m+
      6000*(L+1)^4*(downsetCap L cut+1)+269 := by
  have hs := LightSourceBuild.time_bound N (downsetCap L cut) p m U D E
  have hz := LightZetaStages.time_bound hcut
  unfold time
  omega

end ThreeSum.LightSourceStages
end

section
/-! unit: Submission.ThreeSum.LightSourceRetainedStages (from Submission/Submission/ThreeSum/LightSourceRetainedStages.lean) -/

/-!
# Source stages gathered from a retained original-input histogram

The histogram is built once for a source band and fixed modulus/offset by
`LightSourceHistogram`. This program then gathers the independently trimmed
source for each occurrence vector and runs the actual suffix transforms.
Neither the original array nor the full histogram is rescanned in this loop.
-/

namespace ThreeSum.LightSourceRetainedStages

open Light SubsetAddress LightSubsetAddress LightPascal LightZetaCell

set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def source {L : ℕ} (m : ℕ) (endpoint : Finset (Fin L) → ℤ)
    (flag : Finset (Fin L) → ℕ) (hist : ℕ → ℕ) (S : Finset (Fin L)) : ℤ :=
  ((if flag S = 1 then hist (LightResidues.residue m 1 (endpoint S)) else 0 : ℕ) : ℤ)

theorem source_abs_le {L m B : ℕ} (hm : 0 < m)
    (endpoint : Finset (Fin L) → ℤ) (flag : Finset (Fin L) → ℕ) (hist : ℕ → ℕ)
    (hhist : ∀ r < m, hist r ≤ B) (S : Finset (Fin L)) :
    |source m endpoint flag hist S| ≤ (B : ℤ) := by
  unfold source
  rw [Int.abs_natCast]
  apply Int.ofNat_le.mpr
  split
  · exact hhist _ (LightResidues.residue_lt hm 1 _)
  · omega

/-- Arguments: raw endpoints, independent flags, retained histogram, output
stage base, modulus, reusable work, width, cutoff, mask scratch, exact cap. -/
def body (pGather pZeta : ℕ) : Stmt :=
  (Stmt.seq (
  .call pGather [v 0,v 1,v 2,v 3,v 9,v 4,v 5] 10 ) (
  .call pZeta [v 6,v 7,v 3,v 8,v 5] 10
))

def time (L cut E : ℕ) : ℕ :=
  LightSourceGather.time (downsetCap L cut) E+LightZetaStages.time L cut+100

def space (work L E : ℕ) : ℕ :=
  max (work+(Nat.log 2 (E+1)+2)) (work+tableSize L+(L+1))

def word (L m E B : ℕ) : ℕ :=
  4*E+4*m+16+B+(L+1)*2^(L+1)+2^L*B

structure Procs (P : Program) (pMain : ℕ) where
  pGather : ℕ
  pEmod : ℕ
  pZeta : ℕ
  gather : P[pGather]? = some (LightSourceGather.body pEmod)
  emod : P[pEmod]? = some emodBody
  zeta : LightSourceStages.ZetaProcs P pZeta
  main : P[pMain]? = some (body pGather pZeta)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {raw flags table base m work L cut maskBase E B : ℕ}
    (endpoint : Finset (Fin L) → ℤ) (flag : Finset (Fin L) → ℕ) (hist : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+L+8 ≤ lim.depth)
    (hm : 0 < m) (hcut : cut ≤ L)
    (hraw : raw+downsetCap L cut ≤ base) (hflags : flags+downsetCap L cut ≤ base)
    (htable : table+m ≤ base) (hdata : base+(L+1)*downsetCap L cut ≤ maskBase)
    (hmasks : maskBase+downsetCap L cut ≤ work)
    (hspace : space work L E ≤ lim.space)
    (hword : (word L m E B : ℤ) ≤ lim.word)
    (hrawRead : ∀ i < downsetCap L cut,
      μ (raw+i) = endpoint (SourceTableLayout.setAt L cut i))
    (hrawBound : ∀ S, S.card ≤ cut → |endpoint S| ≤ (E : ℤ))
    (hflagRead : ∀ i < downsetCap L cut,
      μ (flags+i) = (flag (SourceTableLayout.setAt L cut i) : ℤ))
    (hflagBound : ∀ S, S.card ≤ cut → flag S ≤ 1)
    (hhistRead : ∀ r < m, μ (table+r) = (hist r : ℤ))
    (hhistBound : ∀ r < m, hist r ≤ B) :
    Meets lim P pMain d [raw,flags,table,base,m,work,L,cut,maskBase,downsetCap L cut]
      μ (time L cut E) (fun _ ν =>
        LightZetaStages.StoredThrough ν base cut (source m endpoint flag hist) L ∧
        Kept μ ν base) := by
  have hsGather : work+(Nat.log 2 (E+1)+2) ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hsZeta : work+tableSize L+(L+1) ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hwGather : (4*E+4*m+16 : ℤ) ≤ lim.word := by
    have hh : 4*E+4*m+16 ≤ word L m E B := by unfold word; omega
    exact_mod_cast (Int.ofNat_le.mpr hh).trans hword
  have hwB : (B : ℤ) ≤ lim.word := by
    have hh : B ≤ word L m E B := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hwZeta : (((L+1)*2^(L+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : (L+1)*2^(L+1) ≤ word L m E B := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hwValues : ((2^L*B : ℕ) : ℤ) ≤ lim.word := by
    have hh : 2^L*B ≤ word L m E B := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hcap : downsetCap L cut ≤ (L+1)*downsetCap L cut :=
    Nat.le_mul_of_pos_left _ (by omega)
  apply Meets.of_body C.main
  unfold body time
  have hg := LightSourceGather.meets C.gather C.emod (d := d+1) (μ := μ)
    (raw := raw) (flags := flags) (table := table) (dst := base)
    (n := downsetCap L cut) (m := m) (work := work) (U := E) (B := B)
    (fun i => endpoint (SourceTableLayout.setAt L cut i))
    (fun i => flag (SourceTableLayout.setAt L cut i)) hist
    hw (by omega) hm hraw hflags htable (by omega) hsGather hwGather hwB
    hrawRead (fun i hi => hrawBound _ (SourceTableLayout.setAt_card hi))
    hflagRead (fun i hi => hflagBound _ (SourceTableLayout.setAt_card hi)) hhistRead hhistBound
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hg _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hg ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceGather.time, LightZetaStages.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceGather.time, LightZetaStages.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceGather.time, LightZetaStages.time] <;> omega)
      on_goal -1 => (rintro r ν₁ ⟨out,kept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have htableAt : TableAt ν₁ base cut (source m endpoint flag hist) := by
    apply SourceTableLayout.tableAt_of_setAt
    exact out
  have hz := C.zeta.meets (d := d+1) (μ := ν₁) (L := L) (cut := cut)
    (base := base) (maskBase := maskBase) (work := work) (U := B)
    (source m endpoint flag hist) hw hcut hdata hmasks hsZeta hwZeta hwValues htableAt
    (fun S _ => source_abs_le hm endpoint flag hist hhistBound S) (by omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hz _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hz ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceGather.time, LightZetaStages.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceGather.time, LightZetaStages.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceGather.time, LightZetaStages.time] <;> omega)
      on_goal -1 => (rintro r ν₂ ⟨stored,kept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨stored,?_⟩
  intro a ha
  exact (kept₂ a ⟨by omega,Or.inl (by omega)⟩).trans
    (kept₁ a ⟨by omega,Or.inl ha⟩)

def program : Program :=
  [body 1 3,LightSourceGather.body 2,emodBody,LightZetaStages.body 4 5,
    LightDownsetSize.body 9 16,LightZetaPass.body 6 7,
    LightSubsetEnumerationSetup.body 14 18,LightZetaBatch.body 8,
    LightZetaCell.body 9 16 17 15,LightSubsetSetup.body 10 14 15,
    buildBody 11 12,fillBody,rowBody 13,LightArray.linearBody,powTableBody,
    rankBody 15,LightSubsetOffset.body,LightMaskErase.body 17,LightSubsetEnumeration.body 18]

def programProcs : Procs program 0 :=
  ⟨1,2,3,rfl,rfl,⟨4,5,6,18,7,8,9,10,11,12,13,14,15,16,17,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl⟩

theorem program_length : program.length = 19 := rfl

theorem time_bound {L cut E : ℕ} (hcut : cut ≤ L) :
    time L cut E ≤ 157*downsetCap L cut*(Nat.log 2 (E+1)+1)+
      6000*(L+1)^4*(downsetCap L cut+1)+106 := by
  have hg := LightSourceGather.time_bound (downsetCap L cut) E
  have hz := LightZetaStages.time_bound hcut
  unfold time
  omega

end ThreeSum.LightSourceRetainedStages
end

section
/-! unit: Submission.ThreeSum.LightBlockSourceHashes (from Submission/Submission/ThreeSum/LightBlockSourceHashes.lean) -/

/-!
# Constructing both raw endpoint arrays from selected block maps

The program constructs radix-weighted coefficient rows itself, then hashes
each stored subset in both orientations. Both endpoint arrays and the
coefficient rows are retained. The final specialization identifies the
results with the original block encoding, preserving occurrence indices.
-/

namespace ThreeSum.LightBlockSourceHashes

open Light BlockCoefficientRows

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-- Arguments: J, L, radix, occurrences, maps, coefficient-zero,
coefficient-one, masks, left output, right output, mask count, scratch. -/
def body (pCoefficients pHashes : ℕ) : Stmt :=
  (Stmt.seq (
  .call pCoefficients [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 11] 12 ) (Stmt.seq (
  .call pHashes [(Expr.op Op.mul (v 0 ) ( v 1)),v 7,v 8,v 10,v 5,v 6,v 11] 12 ) (
  .call pHashes [(Expr.op Op.mul (v 0 ) ( v 1)),v 7,v 9,v 10,v 6,v 5,v 11] 12
)))

def time (J L n : ℕ) : ℕ :=
  LightBlockCoefficients.time J L + 2*LightMaskHashes.time (J*L) n + 200

def word (J L p U : ℕ) : ℕ :=
  LightBlockCoefficients.word J p U + LightOneHot.word (J*L) (p^J*U)

def space (work J L : ℕ) : ℕ := work + max (J+1) (J*L+1)

structure Procs (P : Program) (pMain : ℕ) where
  pCoefficients : ℕ
  pPowers : ℕ
  pScale : ℕ
  pHashes : ℕ
  pOneHot : ℕ
  coefficients : P[pCoefficients]? = some (LightBlockCoefficients.body pPowers pScale)
  powers : P[pPowers]? = some powTableBody
  scale : P[pScale]? = some LightScaleArray.body
  hashes : P[pHashes]? = some (LightMaskHashes.body pPowers pOneHot)
  onehot : P[pOneHot]? = some (LightOneHot.body pOneHot)
  main : P[pMain]? = some (body pCoefficients pHashes)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {J L p occ maps coeff0 coeff1 masks rawLeft rawRight n work U M : ℕ}
    (sel mask : ℕ → ℕ) (w0 w1 : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hp : 1 ≤ p)
    (hd : d+J*L+2 ≤ lim.depth) (hspace : space work J L ≤ lim.space)
    (hocc : occ+J ≤ coeff0) (hmaps : maps+2*L*M ≤ coeff0)
    (hmasks : masks+n ≤ coeff0) (hc0 : coeff0+J*L ≤ coeff1)
    (hc1 : coeff1+J*L ≤ rawLeft) (hleft : rawLeft+n ≤ rawRight)
    (hright : rawRight+n ≤ work) (hword : (word J L p U : ℤ) ≤ lim.word)
    (hsel : ∀ j < J, sel j < M)
    (hselRead : ∀ j < J, μ (occ+j) = (sel j : ℤ))
    (hread0 : ∀ s < M, ∀ i < L, μ (maps+2*L*s+i) = (w0 s i : ℤ))
    (hread1 : ∀ s < M, ∀ i < L, μ (maps+2*L*s+L+i) = (w1 s i : ℤ))
    (hbound0 : ∀ s < M, ∀ i < L, w0 s i ≤ U)
    (hbound1 : ∀ s < M, ∀ i < L, w1 s i ≤ U)
    (hmaskRead : ∀ i < n, μ (masks+i) = (mask i : ℤ))
    (hmaskLt : ∀ i < n, mask i < 2^(J*L)) :
    Meets lim P pMain d [J,L,p,occ,maps,coeff0,coeff1,masks,rawLeft,rawRight,n,work]
      μ (time J L n) (fun _ ν =>
        (∀ i < n, ν (rawLeft+i) =
          (OneHotMask.eval (flat J L p sel w0) (flat J L p sel w1) (J*L) (mask i) : ℤ)) ∧
        (∀ i < n, ν (rawRight+i) =
          (OneHotMask.eval (flat J L p sel w1) (flat J L p sel w0) (J*L) (mask i) : ℤ)) ∧
        LightBlockCoefficients.Rows ν coeff0 coeff1 L p sel w0 w1 J ∧ Kept μ ν coeff0) := by
  have hsc : work+(J+1) ≤ lim.space :=
    (Nat.add_le_add_left (le_max_left _ _) work).trans hspace
  have hsh : work+(J*L+1) ≤ lim.space :=
    (Nat.add_le_add_left (le_max_right _ _) work).trans hspace
  have hcw : (LightBlockCoefficients.word J p U : ℤ) ≤ lim.word := by
    have hh : LightBlockCoefficients.word J p U ≤ word J L p U := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hhw : (LightOneHot.word (J*L) (p^J*U) : ℤ) ≤ lim.word := by
    have hh : LightOneHot.word (J*L) (p^J*U) ≤ word J L p U := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hwidth : (J : ℤ)*(L : ℤ) ≤ lim.word := by
    have hh : J*L ≤ lim.space := by omega
    exact (by exact_mod_cast hh : (J : ℤ)*(L : ℤ) ≤ lim.space).trans hw
  have hb0 : ∀ i < J*L, flat J L p sel w0 i ≤ p^J*U :=
    fun _ hi => flat_le hp hsel hbound0 hi
  have hb1 : ∀ i < J*L, flat J L p sel w1 i ≤ p^J*U :=
    fun _ hi => flat_le hp hsel hbound1 hi
  apply Meets.of_body S.main
  unfold body time
  have hc := LightBlockCoefficients.meets (d := d+1) (μ := μ)
    (J := J) (L := L) (p := p) (occ := occ) (maps := maps)
    (dst0 := coeff0) (dst1 := coeff1) (work := work) (U := U) (M := M)
    S.coefficients S.powers S.scale sel w0 w1 hw hp hocc hmaps hc0 (by omega)
    hsc hcw (by omega) hsel hselRead hread0 hread1 hbound0 hbound1
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hc _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hc ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockCoefficients.time, LightBlockCoefficients.roundTime, LightMaskHashes.time, LightOneHot.time, LightScaleArray.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBlockCoefficients.time, LightBlockCoefficients.roundTime, LightMaskHashes.time, LightOneHot.time, LightScaleArray.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBlockCoefficients.time, LightBlockCoefficients.roundTime, LightMaskHashes.time, LightOneHot.time, LightScaleArray.time] <;> omega)
      on_goal -1 => (rintro r μ₁ ⟨rows,kept₁,_⟩; try with_unfolding_none refine Ends.skip ?_))
  obtain ⟨rows0,rows1⟩ := rows_flat rows
  have masks₁ : ∀ i < n, μ₁ (masks+i) = (mask i : ℤ) := by
    intro i hi
    exact (kept₁ _ (by omega)).trans (hmaskRead i hi)
  have hl := LightMaskHashes.meets (d := d+1) (μ := μ₁)
    (L := J*L) (masks := masks) (dst := rawLeft) (n := n)
    (src0 := coeff0) (src1 := coeff1) (work := work) (U := p^J*U)
    S.hashes S.powers S.onehot mask (flat J L p sel w0) (flat J L p sel w1)
    hw (by omega) hsh (by omega) (by omega) hc1 (by omega) hhw masks₁ hmaskLt
    rows0 rows1 hb0 hb1
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hl _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hl ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockCoefficients.time, LightBlockCoefficients.roundTime, LightMaskHashes.time, LightOneHot.time, LightScaleArray.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBlockCoefficients.time, LightBlockCoefficients.roundTime, LightMaskHashes.time, LightOneHot.time, LightScaleArray.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBlockCoefficients.time, LightBlockCoefficients.roundTime, LightMaskHashes.time, LightOneHot.time, LightScaleArray.time] <;> omega)
      on_goal -1 => (rintro r μ₂ ⟨leftValues,_,kept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  have masks₂ : ∀ i < n, μ₂ (masks+i) = (mask i : ℤ) := by
    intro i hi
    exact (kept₂ _ ⟨by omega,Or.inl (by omega)⟩).trans (masks₁ i hi)
  have rows0₂ : ∀ i < J*L, μ₂ (coeff0+i) = (flat J L p sel w0 i : ℤ) := by
    intro i hi
    exact (kept₂ _ ⟨by omega,Or.inl (by omega)⟩).trans (rows0 i hi)
  have rows1₂ : ∀ i < J*L, μ₂ (coeff1+i) = (flat J L p sel w1 i : ℤ) := by
    intro i hi
    exact (kept₂ _ ⟨by omega,Or.inl (by omega)⟩).trans (rows1 i hi)
  have hr := LightMaskHashes.meets (d := d+1) (μ := μ₂)
    (L := J*L) (masks := masks) (dst := rawRight) (n := n)
    (src0 := coeff1) (src1 := coeff0) (work := work) (U := p^J*U)
    S.hashes S.powers S.onehot mask (flat J L p sel w1) (flat J L p sel w0)
    hw (by omega) hsh (by omega) (by omega) (by omega) hright hhw masks₂ hmaskLt
    rows1₂ rows0₂ hb1 hb0
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hr _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hr ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockCoefficients.time, LightBlockCoefficients.roundTime, LightMaskHashes.time, LightOneHot.time, LightScaleArray.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBlockCoefficients.time, LightBlockCoefficients.roundTime, LightMaskHashes.time, LightOneHot.time, LightScaleArray.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBlockCoefficients.time, LightBlockCoefficients.roundTime, LightMaskHashes.time, LightOneHot.time, LightScaleArray.time] <;> omega)
      on_goal -1 => (rintro r μ₃ ⟨rightValues,_,kept₃⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,rightValues,?_,?_⟩
  · intro i hi
    exact (kept₃ _ ⟨by omega,Or.inl (by omega)⟩).trans (leftValues i hi)
  · intro a ha i hi
    have he := LightBlockCoefficients.row_end_le (L := L) ha
    constructor
    · exact (kept₃ _ ⟨by omega,Or.inl (by omega)⟩).trans
        ((kept₂ _ ⟨by omega,Or.inl (by omega)⟩).trans (rows a ha i hi).1)
    · exact (kept₃ _ ⟨by omega,Or.inl (by omega)⟩).trans
        ((kept₂ _ ⟨by omega,Or.inl (by omega)⟩).trans (rows a ha i hi).2)
  · intro a ha
    exact (kept₃ _ ⟨by omega,Or.inl (by omega)⟩).trans
      ((kept₂ _ ⟨by omega,Or.inl (by omega)⟩).trans (kept₁ a ha))

def program : Program :=
  [body 1 4,LightBlockCoefficients.body 2 3,powTableBody,LightScaleArray.body,
    LightMaskHashes.body 2 5,LightOneHot.body 5]

def programProcs : Procs program 0 := ⟨1,2,3,4,5,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The fixed program returns the exact original block endpoints, rather
than an unspecified hash function supplied by its caller. -/
theorem program_meets
    {μ : ℕ → ℤ} {h J occ maps coeff0 coeff1 masks rawLeft rawRight n work : ℕ}
    (o : BlockEncoding.Occurrences h J)
    (sets : ℕ → Finset (BlockRows.Coord J (512*h)))
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hd : d+J*(512*h)+2 ≤ lim.depth)
    (hspace : space work J (512*h) ≤ lim.space)
    (hocc : occ+J ≤ coeff0)
    (hmaps : maps+2*(512*h)*GlobalEncoding.scheduleSize h ≤ coeff0)
    (hmasks : masks+n ≤ coeff0) (hc0 : coeff0+J*(512*h) ≤ coeff1)
    (hc1 : coeff1+J*(512*h) ≤ rawLeft) (hleft : rawLeft+n ≤ rawRight)
    (hright : rawRight+n ≤ work)
    (hword : (word J (512*h) (LocalCoverBounds.localPrime h)
      (LocalCoverBounds.localPrime h) : ℤ) ≤ lim.word)
    (hselRead : ∀ j < J, μ (occ+j) = (occurrenceIndices o j : ℤ))
    (hread0 : ∀ s < GlobalEncoding.scheduleSize h, ∀ i < 512*h,
      μ (maps+2*(512*h)*s+i) = (mapRow h false s i : ℤ))
    (hread1 : ∀ s < GlobalEncoding.scheduleSize h, ∀ i < 512*h,
      μ (maps+2*(512*h)*s+512*h+i) = (mapRow h true s i : ℤ))
    (hmaskRead : ∀ i < n,
      μ (masks+i) = (SubsetAddress.subsetMask (BlockIndex.indexSet (sets i)) : ℤ)) :
    Meets lim program 0 d
      [J,512*h,LocalCoverBounds.localPrime h,occ,maps,coeff0,coeff1,masks,
        rawLeft,rawRight,n,work] μ (time J (512*h) n) (fun _ ν =>
        (∀ i < n, ν (rawLeft+i) = BlockEncoding.endpointLeft o (sets i)) ∧
        (∀ i < n, ν (rawRight+i) = BlockEncoding.endpointRight o (sets i)) ∧
        LightBlockCoefficients.Rows ν coeff0 coeff1 (512*h) (LocalCoverBounds.localPrime h)
          (occurrenceIndices o) (mapRow h false) (mapRow h true) J ∧
        Kept μ ν coeff0) := by
  have run := programProcs.meets (d := d) (μ := μ) (J := J) (L := 512*h)
    (p := LocalCoverBounds.localPrime h) (occ := occ) (maps := maps)
    (coeff0 := coeff0) (coeff1 := coeff1) (masks := masks) (rawLeft := rawLeft)
    (rawRight := rawRight) (n := n) (work := work) (U := LocalCoverBounds.localPrime h)
    (M := GlobalEncoding.scheduleSize h) (occurrenceIndices o)
    (fun i => SubsetAddress.subsetMask (BlockIndex.indexSet (sets i)))
    (mapRow h false) (mapRow h true) hw (LocalCoverBounds.localPrime_pos h)
    hd hspace hocc hmaps hmasks hc0 hc1 hleft hright hword
    (fun _ hj => occurrenceIndices_lt o hj) hselRead hread0 hread1
    (fun _ hs _ hi => mapRow_le false hs hi) (fun _ hs _ hi => mapRow_le true hs hi)
    hmaskRead (fun i _ => (SubsetAddress.subsetMask_isMask (BlockIndex.indexSet (sets i))).1)
  refine run.mono le_rfl ?_
  rintro r ν ⟨leftValues,rightValues,rows,kept⟩
  exact ⟨fun i hi => (leftValues i hi).trans (eval_left o (sets i)),
    fun i hi => (rightValues i hi).trans (eval_right o (sets i)),rows,kept⟩

theorem time_bound (J L n : ℕ) :
    time J L n ≤ 300*(J+1)*(L+1)+600*(J*L+1)*(n+1)+200 := by
  have hc := LightBlockCoefficients.time_bound J L
  have hh := LightMaskHashes.time_bound (J*L) n
  unfold time
  nlinarith

end ThreeSum.LightBlockSourceHashes
end

section
/-! unit: Submission.ThreeSum.LightBlockSourceBuild (from Submission/Submission/ThreeSum/LightBlockSourceBuild.lean) -/

/-!
# Original block-source multiplicities from the costed constructor

These contracts specialize the actual histogram-and-gather program to the
unchanged block encoding. Endpoint bounds follow from the constructed
coefficient rows; they are not extra semantic assumptions about the encoder.
The original input enumeration explicitly retains individual incidences.
-/

namespace ThreeSum.LightBlockSourceBuild

open Light BlockEncoding BlockCoefficientRows BlockSourceEncoding
open LocalCoverBounds

set_option maxHeartbeats 1500000

def endpointBound (h J : ℕ) : ℕ := J*(512*h)*(localPrime h^J*localPrime h)

theorem flat_bound {h J : ℕ} (o : Occurrences h J) (b : Bool) {i : ℕ}
    (hi : i < J*(512*h)) :
    flat J (512*h) (localPrime h) (occurrenceIndices o) (mapRow h b) i ≤
      localPrime h^J*localPrime h := by
  exact flat_le (localPrime_pos h) (fun _ hj => occurrenceIndices_lt o hj)
    (fun _ hs _ hk => mapRow_le b hs hk) hi

theorem endpointLeft_abs_le {h J : ℕ} (o : Occurrences h J)
    (S : Finset (BlockRows.Coord J (512*h))) :
    |endpointLeft o S| ≤ (endpointBound h J : ℤ) := by
  rw [← eval_left o S,Int.abs_natCast]
  exact Int.ofNat_le.mpr (OneHotMask.eval_le
    (fun _ hi => flat_bound o false hi) (fun _ hi => flat_bound o true hi))

theorem endpointRight_abs_le {h J : ℕ} (o : Occurrences h J)
    (S : Finset (BlockRows.Coord J (512*h))) :
    |endpointRight o S| ≤ (endpointBound h J : ℤ) := by
  rw [← eval_right o S,Int.abs_natCast]
  exact Int.ofNat_le.mpr (OneHotMask.eval_le
    (fun _ hi => flat_bound o true hi) (fun _ hi => flat_bound o false hi))

theorem left_value {β : Type*} [DecidableEq β] {h J N : ℕ}
    (o : Occurrences h J) (p : ℕ) (B : Finset β) (b : β → ℤ)
    (sets : ℕ → Finset (BlockRows.Coord J (512*h))) (values : ℕ → ℤ)
    (e : Fin N ≃ B) (hvalues : ∀ i : Fin N, values i.val = b (e i)) (i : ℕ) :
    LightSourceGather.value (modulus h J) (fun i => endpointLeft o (sets i))
      (fun i => if LeftAllowed o (sets i) then 1 else 0)
      (fun r => LightHistogram.count
        (fun j => LightSourceResidues.key p (modulus h J) 0 (values j)) r N) i =
      leftWeights o (p : ℤ) B b (sets i) := by
  rw [leftWeights_eq_histogram o p B b (sets i) values e hvalues]
  unfold LightSourceGather.value
  by_cases ha : LeftAllowed o (sets i) <;> simp [ha]

theorem right_value {β : Type*} [DecidableEq β] {h J N : ℕ}
    (o : Occurrences h J) (p : ℕ) (shift : ℤ) (C : Finset β) (c : β → ℤ)
    (sets : ℕ → Finset (BlockRows.Coord J (512*h))) (values : ℕ → ℤ)
    (e : Fin N ≃ C) (hvalues : ∀ i : Fin N, values i.val = c (e i)) (i : ℕ) :
    LightSourceGather.value (modulus h J) (fun i => endpointRight o (sets i))
      (fun i => if RightAllowed o (sets i) then 1 else 0)
      (fun r => LightHistogram.count
        (fun j => LightSourceResidues.key p (modulus h J) shift (values j)) r N) i =
      rightWeights o (p : ℤ) shift C c (sets i) := by
  rw [rightWeights_eq_histogram o p shift C c (sets i) values e hvalues]
  unfold LightSourceGather.value
  by_cases ha : RightAllowed o (sets i) <;> simp [ha]

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets_left {β : Type*} [DecidableEq β] {pMain : ℕ}
    (S : LightSourceBuild.Procs P pMain)
    {μ : ℕ → ℤ} {h J src N raw flags n p hist dst codes work U : ℕ}
    (o : Occurrences h J) (B : Finset β) (b : β → ℤ)
    (sets : ℕ → Finset (BlockRows.Coord J (512*h))) (e : Fin N ≃ B)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth) (hp : 0 < p)
    (hsrc : src+N ≤ hist) (hraw : raw+n ≤ hist) (hflags : flags+n ≤ hist)
    (hhist : hist+modulus h J ≤ dst) (hdst : dst+n ≤ codes) (hcodes : codes+N ≤ work)
    (hspace : LightSourceBuild.space work p U 0 (endpointBound h J) ≤ lim.space)
    (hword : (LightSourceBuild.word p (modulus h J) U 0 (endpointBound h J) : ℤ) ≤ lim.word)
    (hvalues : ∀ i < N, |μ (src+i)| ≤ (U : ℤ))
    (hinput : ∀ i : Fin N, μ (src+i.val) = b (e i))
    (hrawRead : ∀ i < n, μ (raw+i) = endpointLeft o (sets i))
    (hflagRead : ∀ i < n, μ (flags+i) = (if LeftAllowed o (sets i) then 1 else 0 : ℕ)) :
    Meets lim P pMain d [src,N,raw,flags,n,p,modulus h J,hist,dst,codes,work,0]
      μ (LightSourceBuild.time N n p (modulus h J) U 0 (endpointBound h J))
      (fun _ ν => (∀ i < n, ν (dst+i) = (leftWeights o (p : ℤ) B b (sets i) : ℤ)) ∧
        Kept μ ν hist) := by
  have run := S.meets (d := d) (μ := μ) (src := src) (N := N) (raw := raw)
    (flags := flags) (n := n) (p := p) (m := modulus h J) (hist := hist) (dst := dst)
    (codes := codes) (work := work) (U := U) (D := 0) (E := endpointBound h J) (shift := 0)
    (fun i => endpointLeft o (sets i)) (fun i => if LeftAllowed o (sets i) then 1 else 0)
    hw hd hp (modulus_pos h J) hsrc hraw hflags hhist hdst hcodes hspace (by simp)
    hword hvalues hrawRead (fun i _ => endpointLeft_abs_le o (sets i)) hflagRead
    (fun i _ => by split <;> omega)
  refine run.mono le_rfl ?_
  rintro r ν ⟨out,_,kept⟩
  refine ⟨?_,kept⟩
  intro i hi
  rw [out i hi,left_value o p B b sets (fun j => μ (src+j)) e hinput i]

theorem meets_right {β : Type*} [DecidableEq β] {pMain : ℕ}
    (S : LightSourceBuild.Procs P pMain)
    {μ : ℕ → ℤ} {h J src N raw flags n p hist dst codes work U D : ℕ} {shift : ℤ}
    (o : Occurrences h J) (C : Finset β) (c : β → ℤ)
    (sets : ℕ → Finset (BlockRows.Coord J (512*h))) (e : Fin N ≃ C)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth) (hp : 0 < p)
    (hsrc : src+N ≤ hist) (hraw : raw+n ≤ hist) (hflags : flags+n ≤ hist)
    (hhist : hist+modulus h J ≤ dst) (hdst : dst+n ≤ codes) (hcodes : codes+N ≤ work)
    (hspace : LightSourceBuild.space work p U D (endpointBound h J) ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ))
    (hword : (LightSourceBuild.word p (modulus h J) U D (endpointBound h J) : ℤ) ≤ lim.word)
    (hvalues : ∀ i < N, |μ (src+i)| ≤ (U : ℤ))
    (hinput : ∀ i : Fin N, μ (src+i.val) = c (e i))
    (hrawRead : ∀ i < n, μ (raw+i) = endpointRight o (sets i))
    (hflagRead : ∀ i < n, μ (flags+i) = (if RightAllowed o (sets i) then 1 else 0 : ℕ)) :
    Meets lim P pMain d [src,N,raw,flags,n,p,modulus h J,hist,dst,codes,work,shift]
      μ (LightSourceBuild.time N n p (modulus h J) U D (endpointBound h J))
      (fun _ ν => (∀ i < n, ν (dst+i) = (rightWeights o (p : ℤ) shift C c (sets i) : ℤ)) ∧
        Kept μ ν hist) := by
  have run := S.meets (d := d) (μ := μ) (src := src) (N := N) (raw := raw)
    (flags := flags) (n := n) (p := p) (m := modulus h J) (hist := hist) (dst := dst)
    (codes := codes) (work := work) (U := U) (D := D) (E := endpointBound h J) (shift := shift)
    (fun i => endpointRight o (sets i)) (fun i => if RightAllowed o (sets i) then 1 else 0)
    hw hd hp (modulus_pos h J) hsrc hraw hflags hhist hdst hcodes hspace hshift
    hword hvalues hrawRead (fun i _ => endpointRight_abs_le o (sets i)) hflagRead
    (fun i _ => by split <;> omega)
  refine run.mono le_rfl ?_
  rintro r ν ⟨out,_,kept⟩
  refine ⟨?_,kept⟩
  intro i hi
  rw [out i hi,right_value o p shift C c sets (fun j => μ (src+j)) e hinput i]

end ThreeSum.LightBlockSourceBuild
end

section
/-! unit: Submission.ThreeSum.BlockSourceTableLayout (from Submission/Submission/ThreeSum/BlockSourceTableLayout.lean) -/

/-! # Compact source arrays in the unchanged block-query coordinate system -/

namespace ThreeSum.BlockSourceTableLayout

open SubsetAddress BlockIndex BlockEncoding BlockRows GlobalEncoding

def sets (h J cut i : ℕ) : Finset (Coord J (512*h)) :=
  unindexSet (SourceTableLayout.setAt (J*(512*h)) cut i)

theorem mask_sets {h J cut i : ℕ} (hi : i < downsetCap (J*(512*h)) cut) :
    subsetMask (indexSet (sets h J cut i)) = SourceTableLayout.maskAt (J*(512*h)) cut i := by
  rw [sets,index_unindex,SourceTableLayout.subsetMask_setAt hi]

theorem sets_subsetRank {h J cut : ℕ} (S : Finset (Coord J (512*h)))
    (hS : S.card ≤ cut) :
    sets h J cut (subsetRank (indexSet S)) = S := by
  rw [sets,SourceTableLayout.setAt_subsetRank (indexSet S) (by simpa using hS),unindex_index]

theorem left_tableAt {β : Type*} [Fintype β] [DecidableEq β]
    {h J cut base : ℕ} {μ : ℕ → ℤ}
    (P : ℤ) (B : Finset β) (b : β → ℤ) (q : GlobalOutput h J)
    (hread : ∀ i < downsetCap (J*(512*h)) cut,
      μ (base+i) = (leftWeights (outputOccurrences q) P B b (sets h J cut i) : ℤ)) :
    LightZetaCell.TableAt μ base cut (BlockIndexedQuery.leftSource P B b q) := by
  apply SourceTableLayout.tableAt_of_setAt
  exact hread

theorem right_tableAt {β : Type*} [Fintype β] [DecidableEq β]
    {h J cut base : ℕ} {μ : ℕ → ℤ}
    (P shift : ℤ) (C : Finset β) (c : β → ℤ) (q : GlobalOutput h J)
    (hread : ∀ i < downsetCap (J*(512*h)) cut,
      μ (base+i) = (rightWeights (outputOccurrences q) P shift C c (sets h J cut i) : ℤ)) :
    LightZetaCell.TableAt μ base cut (BlockIndexedQuery.rightSource P shift C c q) := by
  apply SourceTableLayout.tableAt_of_setAt
  exact hread

end ThreeSum.BlockSourceTableLayout
end

section
/-! unit: Submission.ThreeSum.LightBlockSourceStages (from Submission/Submission/ThreeSum/LightBlockSourceStages.lean) -/

/-!
# Stored suffix stages of the original block source functions

The physical original-input array is related to its finite input set by an
explicit array-index equivalence. The program builds its histogram, gathers
the exact endpoint multiplicities, and constructs every retained suffix stage
of the unchanged `BlockIndexedQuery.leftSource` or `rightSource` function.
-/

namespace ThreeSum.LightBlockSourceStages

open Light BlockEncoding BlockIndex BlockSourceEncoding GlobalEncoding
open SubsetAddress LightBlockSourceBuild

set_option maxHeartbeats 1800000

theorem source_eq_left {β : Type*} [Fintype β] [DecidableEq β]
    {h J N src : ℕ} (μ : ℕ → ℤ) (p : ℕ) (B : Finset β) (b : β → ℤ)
    (q : GlobalOutput h J) (e : Fin N ≃ B)
    (hinput : ∀ i : Fin N, μ (src+i.val) = b (e i)) :
    LightSourceStages.source μ src N p (modulus h J) 0
      (fun S => endpointLeft (outputOccurrences q) (unindexSet S))
      (fun S => if LeftAllowed (outputOccurrences q) (unindexSet S) then 1 else 0) =
      BlockIndexedQuery.leftSource (p : ℤ) B b q := by
  funext S
  exact congrArg (fun n : ℕ => (n : ℤ))
    (left_value (outputOccurrences q) p B b (fun _ => unindexSet S)
      (fun i => μ (src+i)) e hinput 0)

theorem source_eq_right {β : Type*} [Fintype β] [DecidableEq β]
    {h J N src : ℕ} (μ : ℕ → ℤ) (p : ℕ) (shift : ℤ) (C : Finset β) (c : β → ℤ)
    (q : GlobalOutput h J) (e : Fin N ≃ C)
    (hinput : ∀ i : Fin N, μ (src+i.val) = c (e i)) :
    LightSourceStages.source μ src N p (modulus h J) shift
      (fun S => endpointRight (outputOccurrences q) (unindexSet S))
      (fun S => if RightAllowed (outputOccurrences q) (unindexSet S) then 1 else 0) =
      BlockIndexedQuery.rightSource (p : ℤ) shift C c q := by
  funext S
  exact congrArg (fun n : ℕ => (n : ℤ))
    (right_value (outputOccurrences q) p shift C c (fun _ => unindexSet S)
      (fun i => μ (src+i)) e hinput 0)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets_left {β : Type*} [Fintype β] [DecidableEq β] {pMain : ℕ}
    (C : LightSourceStages.Procs P pMain)
    {μ : ℕ → ℤ} {h J src N raw flags p hist base codes work cut maskBase U : ℕ}
    (B : Finset β) (b : β → ℤ) (q : GlobalOutput h J) (e : Fin N ≃ B)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+8 ≤ lim.depth)
    (hp : 0 < p) (hcut : cut ≤ J*(512*h))
    (hsrc : src+N ≤ hist) (hraw : raw+downsetCap (J*(512*h)) cut ≤ hist)
    (hflags : flags+downsetCap (J*(512*h)) cut ≤ hist)
    (hhist : hist+modulus h J ≤ base)
    (hdata : base+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ maskBase)
    (hmasks : maskBase+downsetCap (J*(512*h)) cut ≤ codes) (hcodes : codes+N ≤ work)
    (hspace : LightSourceStages.space work (J*(512*h)) p U 0 (endpointBound h J) ≤ lim.space)
    (hword : (LightSourceStages.word N (J*(512*h)) p (modulus h J) U 0 (endpointBound h J) : ℤ) ≤ lim.word)
    (hvalues : ∀ i < N, |μ (src+i)| ≤ (U : ℤ))
    (hinput : ∀ i : Fin N, μ (src+i.val) = b (e i))
    (hrawRead : ∀ i < downsetCap (J*(512*h)) cut,
      μ (raw+i) = endpointLeft (outputOccurrences q) (BlockSourceTableLayout.sets h J cut i))
    (hflagRead : ∀ i < downsetCap (J*(512*h)) cut,
      μ (flags+i) = (if LeftAllowed (outputOccurrences q) (BlockSourceTableLayout.sets h J cut i)
        then 1 else 0 : ℕ)) :
    Meets lim P pMain d
      [src,N,raw,flags,p,modulus h J,hist,base,codes,work,0,J*(512*h),cut,maskBase,
        downsetCap (J*(512*h)) cut]
      μ (LightSourceStages.time N (J*(512*h)) cut p (modulus h J) U 0 (endpointBound h J))
      (fun _ ν => LightZetaStages.StoredThrough ν base cut
        (BlockIndexedQuery.leftSource (p : ℤ) B b q) (J*(512*h)) ∧ Kept μ ν hist) := by
  have run := C.meets (d := d) (μ := μ) (src := src) (N := N) (raw := raw) (flags := flags)
    (p := p) (m := modulus h J) (hist := hist) (base := base) (codes := codes) (work := work)
    (L := J*(512*h)) (cut := cut) (maskBase := maskBase) (U := U) (D := 0)
    (E := endpointBound h J) (shift := 0)
    (fun S => endpointLeft (outputOccurrences q) (unindexSet S))
    (fun S => if LeftAllowed (outputOccurrences q) (unindexSet S) then 1 else 0)
    hw hd hp (modulus_pos h J) hcut hsrc hraw hflags hhist hdata hmasks hcodes
    hspace (by simp) hword hvalues hrawRead
    (fun S _ => endpointLeft_abs_le (outputOccurrences q) (unindexSet S)) hflagRead
    (fun S _ => by split <;> omega)
  rw [source_eq_left μ p B b q e hinput] at run
  exact run.mono le_rfl (fun _ _ h => ⟨h.1,h.2.2⟩)

theorem meets_right {β : Type*} [Fintype β] [DecidableEq β] {pMain : ℕ}
    (C : LightSourceStages.Procs P pMain)
    {μ : ℕ → ℤ} {h J src N raw flags p hist base codes work cut maskBase U D : ℕ} {shift : ℤ}
    (B : Finset β) (b : β → ℤ) (q : GlobalOutput h J) (e : Fin N ≃ B)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+8 ≤ lim.depth)
    (hp : 0 < p) (hcut : cut ≤ J*(512*h))
    (hsrc : src+N ≤ hist) (hraw : raw+downsetCap (J*(512*h)) cut ≤ hist)
    (hflags : flags+downsetCap (J*(512*h)) cut ≤ hist)
    (hhist : hist+modulus h J ≤ base)
    (hdata : base+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ maskBase)
    (hmasks : maskBase+downsetCap (J*(512*h)) cut ≤ codes) (hcodes : codes+N ≤ work)
    (hspace : LightSourceStages.space work (J*(512*h)) p U D (endpointBound h J) ≤ lim.space)
    (hshift : |shift| ≤ (D : ℤ))
    (hword : (LightSourceStages.word N (J*(512*h)) p (modulus h J) U D (endpointBound h J) : ℤ) ≤ lim.word)
    (hvalues : ∀ i < N, |μ (src+i)| ≤ (U : ℤ))
    (hinput : ∀ i : Fin N, μ (src+i.val) = b (e i))
    (hrawRead : ∀ i < downsetCap (J*(512*h)) cut,
      μ (raw+i) = endpointRight (outputOccurrences q) (BlockSourceTableLayout.sets h J cut i))
    (hflagRead : ∀ i < downsetCap (J*(512*h)) cut,
      μ (flags+i) = (if RightAllowed (outputOccurrences q) (BlockSourceTableLayout.sets h J cut i)
        then 1 else 0 : ℕ)) :
    Meets lim P pMain d
      [src,N,raw,flags,p,modulus h J,hist,base,codes,work,shift,J*(512*h),cut,maskBase,
        downsetCap (J*(512*h)) cut]
      μ (LightSourceStages.time N (J*(512*h)) cut p (modulus h J) U D (endpointBound h J))
      (fun _ ν => LightZetaStages.StoredThrough ν base cut
        (BlockIndexedQuery.rightSource (p : ℤ) shift B b q) (J*(512*h)) ∧ Kept μ ν hist) := by
  have run := C.meets (d := d) (μ := μ) (src := src) (N := N) (raw := raw) (flags := flags)
    (p := p) (m := modulus h J) (hist := hist) (base := base) (codes := codes) (work := work)
    (L := J*(512*h)) (cut := cut) (maskBase := maskBase) (U := U) (D := D)
    (E := endpointBound h J) (shift := shift)
    (fun S => endpointRight (outputOccurrences q) (unindexSet S))
    (fun S => if RightAllowed (outputOccurrences q) (unindexSet S) then 1 else 0)
    hw hd hp (modulus_pos h J) hcut hsrc hraw hflags hhist hdata hmasks hcodes
    hspace hshift hword hvalues hrawRead
    (fun S _ => endpointRight_abs_le (outputOccurrences q) (unindexSet S)) hflagRead
    (fun S _ => by split <;> omega)
  rw [source_eq_right μ p shift B b q e hinput] at run
  exact run.mono le_rfl (fun _ _ h => ⟨h.1,h.2.2⟩)

end ThreeSum.LightBlockSourceStages
end

section
/-! unit: Submission.ThreeSum.LightBlockSourceRetainedStages (from Submission/Submission/ThreeSum/LightBlockSourceRetainedStages.lean) -/

/-!
# Exact block source stages using the shared original-input histograms

The histogram read condition is the ordinary output of the already costed
`LightSourceHistogram` program. The physical array-index equivalence supplies
its semantic connection to the finite original input set. Once retained, this
same histogram supports every occurrence vector of the corresponding band.
-/

namespace ThreeSum.LightBlockSourceRetainedStages

open Light BlockEncoding BlockIndex BlockSourceEncoding GlobalEncoding
open SubsetAddress LightBlockSourceBuild

set_option maxHeartbeats 1800000

def histogram (p m : ℕ) (shift : ℤ) (v : ℕ → ℤ) (N r : ℕ) : ℕ :=
  LightHistogram.count (fun j => LightSourceResidues.key p m shift (v j)) r N

theorem histogram_le (p m : ℕ) (shift : ℤ) (v : ℕ → ℤ) (N r : ℕ) :
    histogram p m shift v N r ≤ N := LightHistogram.count_le ..

theorem source_eq_left {β : Type*} [Fintype β] [DecidableEq β]
    {h J N : ℕ} (p : ℕ) (B : Finset β) (b : β → ℤ)
    (q : GlobalOutput h J) (v : ℕ → ℤ) (e : Fin N ≃ B)
    (hinput : ∀ i : Fin N, v i.val = b (e i)) :
    LightSourceRetainedStages.source (modulus h J)
      (fun S => endpointLeft (outputOccurrences q) (unindexSet S))
      (fun S => if LeftAllowed (outputOccurrences q) (unindexSet S) then 1 else 0)
      (histogram p (modulus h J) 0 v N) = BlockIndexedQuery.leftSource (p : ℤ) B b q := by
  funext S
  exact congrArg (fun n : ℕ => (n : ℤ))
    (left_value (outputOccurrences q) p B b (fun _ => unindexSet S) v e hinput 0)

theorem source_eq_right {β : Type*} [Fintype β] [DecidableEq β]
    {h J N : ℕ} (p : ℕ) (shift : ℤ) (B : Finset β) (b : β → ℤ)
    (q : GlobalOutput h J) (v : ℕ → ℤ) (e : Fin N ≃ B)
    (hinput : ∀ i : Fin N, v i.val = b (e i)) :
    LightSourceRetainedStages.source (modulus h J)
      (fun S => endpointRight (outputOccurrences q) (unindexSet S))
      (fun S => if RightAllowed (outputOccurrences q) (unindexSet S) then 1 else 0)
      (histogram p (modulus h J) shift v N) =
      BlockIndexedQuery.rightSource (p : ℤ) shift B b q := by
  funext S
  exact congrArg (fun n : ℕ => (n : ℤ))
    (right_value (outputOccurrences q) p shift B b (fun _ => unindexSet S) v e hinput 0)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets_left {β : Type*} [Fintype β] [DecidableEq β] {pMain : ℕ}
    (C : LightSourceRetainedStages.Procs P pMain)
    {μ : ℕ → ℤ} {h J N raw flags p table base work cut maskBase : ℕ}
    (B : Finset β) (b : β → ℤ) (q : GlobalOutput h J) (v : ℕ → ℤ) (e : Fin N ≃ B)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+8 ≤ lim.depth)
    (hcut : cut ≤ J*(512*h))
    (hraw : raw+downsetCap (J*(512*h)) cut ≤ base)
    (hflags : flags+downsetCap (J*(512*h)) cut ≤ base)
    (htable : table+modulus h J ≤ base)
    (hdata : base+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ maskBase)
    (hmasks : maskBase+downsetCap (J*(512*h)) cut ≤ work)
    (hspace : LightSourceRetainedStages.space work (J*(512*h)) (endpointBound h J) ≤ lim.space)
    (hword : (LightSourceRetainedStages.word (J*(512*h)) (modulus h J) (endpointBound h J) N : ℤ) ≤ lim.word)
    (hinput : ∀ i : Fin N, v i.val = b (e i))
    (hhistRead : ∀ r < modulus h J, μ (table+r) = (histogram p (modulus h J) 0 v N r : ℤ))
    (hrawRead : ∀ i < downsetCap (J*(512*h)) cut,
      μ (raw+i) = endpointLeft (outputOccurrences q) (BlockSourceTableLayout.sets h J cut i))
    (hflagRead : ∀ i < downsetCap (J*(512*h)) cut,
      μ (flags+i) = (if LeftAllowed (outputOccurrences q) (BlockSourceTableLayout.sets h J cut i)
        then 1 else 0 : ℕ)) :
    Meets lim P pMain d
      [raw,flags,table,base,modulus h J,work,J*(512*h),cut,maskBase,downsetCap (J*(512*h)) cut]
      μ (LightSourceRetainedStages.time (J*(512*h)) cut (endpointBound h J))
      (fun _ ν => LightZetaStages.StoredThrough ν base cut
        (BlockIndexedQuery.leftSource (p : ℤ) B b q) (J*(512*h)) ∧ Kept μ ν base) := by
  have run := C.meets (d := d) (μ := μ) (raw := raw) (flags := flags)
    (table := table) (base := base) (m := modulus h J) (work := work)
    (L := J*(512*h)) (cut := cut) (maskBase := maskBase) (E := endpointBound h J) (B := N)
    (fun S => endpointLeft (outputOccurrences q) (unindexSet S))
    (fun S => if LeftAllowed (outputOccurrences q) (unindexSet S) then 1 else 0)
    (histogram p (modulus h J) 0 v N)
    hw hd (modulus_pos h J) hcut hraw hflags htable hdata hmasks hspace hword hrawRead
    (fun S _ => endpointLeft_abs_le (outputOccurrences q) (unindexSet S)) hflagRead
    (fun S _ => by split <;> omega) hhistRead (fun r _ => histogram_le ..)
  rw [source_eq_left p B b q v e hinput] at run
  exact run

theorem meets_right {β : Type*} [Fintype β] [DecidableEq β] {pMain : ℕ}
    (C : LightSourceRetainedStages.Procs P pMain)
    {μ : ℕ → ℤ} {h J N raw flags p table base work cut maskBase : ℕ} {shift : ℤ}
    (B : Finset β) (b : β → ℤ) (q : GlobalOutput h J) (v : ℕ → ℤ) (e : Fin N ≃ B)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*(512*h)+8 ≤ lim.depth)
    (hcut : cut ≤ J*(512*h))
    (hraw : raw+downsetCap (J*(512*h)) cut ≤ base)
    (hflags : flags+downsetCap (J*(512*h)) cut ≤ base)
    (htable : table+modulus h J ≤ base)
    (hdata : base+(J*(512*h)+1)*downsetCap (J*(512*h)) cut ≤ maskBase)
    (hmasks : maskBase+downsetCap (J*(512*h)) cut ≤ work)
    (hspace : LightSourceRetainedStages.space work (J*(512*h)) (endpointBound h J) ≤ lim.space)
    (hword : (LightSourceRetainedStages.word (J*(512*h)) (modulus h J) (endpointBound h J) N : ℤ) ≤ lim.word)
    (hinput : ∀ i : Fin N, v i.val = b (e i))
    (hhistRead : ∀ r < modulus h J, μ (table+r) = (histogram p (modulus h J) shift v N r : ℤ))
    (hrawRead : ∀ i < downsetCap (J*(512*h)) cut,
      μ (raw+i) = endpointRight (outputOccurrences q) (BlockSourceTableLayout.sets h J cut i))
    (hflagRead : ∀ i < downsetCap (J*(512*h)) cut,
      μ (flags+i) = (if RightAllowed (outputOccurrences q) (BlockSourceTableLayout.sets h J cut i)
        then 1 else 0 : ℕ)) :
    Meets lim P pMain d
      [raw,flags,table,base,modulus h J,work,J*(512*h),cut,maskBase,downsetCap (J*(512*h)) cut]
      μ (LightSourceRetainedStages.time (J*(512*h)) cut (endpointBound h J))
      (fun _ ν => LightZetaStages.StoredThrough ν base cut
        (BlockIndexedQuery.rightSource (p : ℤ) shift B b q) (J*(512*h)) ∧ Kept μ ν base) := by
  have run := C.meets (d := d) (μ := μ) (raw := raw) (flags := flags)
    (table := table) (base := base) (m := modulus h J) (work := work)
    (L := J*(512*h)) (cut := cut) (maskBase := maskBase) (E := endpointBound h J) (B := N)
    (fun S => endpointRight (outputOccurrences q) (unindexSet S))
    (fun S => if RightAllowed (outputOccurrences q) (unindexSet S) then 1 else 0)
    (histogram p (modulus h J) shift v N)
    hw hd (modulus_pos h J) hcut hraw hflags htable hdata hmasks hspace hword hrawRead
    (fun S _ => endpointRight_abs_le (outputOccurrences q) (unindexSet S)) hflagRead
    (fun S _ => by split <;> omega) hhistRead (fun r _ => histogram_le ..)
  rw [source_eq_right p shift B b q v e hinput] at run
  exact run

end ThreeSum.LightBlockSourceRetainedStages
end

section
/-! unit: Submission.ThreeSum.LightSourceRowScan (from Submission/Submission/ThreeSum/LightSourceRowScan.lean) -/

/-!
# Counting and hashing one physical block row

A single scan of the Boolean row constructs its cardinality and both raw
one-hot hashes. The two orientations are accumulated independently from the
stored unscaled map rows. All arithmetic is explicitly word bounded.
-/

namespace ThreeSum.LightSourceRowScan

open Light Finset
open scoped BigOperators

set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def count (bits : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, bits i

def hash (bits w0 w1 : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ range n, if bits i=1 then w1 i else w0 i

@[simp] theorem count_zero (bits : ℕ → ℕ) : count bits 0=0 := by simp [count]
@[simp] theorem hash_zero (bits w0 w1 : ℕ → ℕ) : hash bits w0 w1 0=0 := by simp [hash]

theorem count_succ (bits : ℕ → ℕ) (n : ℕ) : count bits (n+1)=count bits n+bits n :=
  Finset.sum_range_succ _ _

theorem hash_succ (bits w0 w1 : ℕ → ℕ) (n : ℕ) :
    hash bits w0 w1 (n+1)=hash bits w0 w1 n+(if bits n=1 then w1 n else w0 n) :=
  Finset.sum_range_succ _ _

theorem count_le {L j : ℕ} (bits : ℕ → ℕ) (hb : ∀ i < L, bits i ≤ 1) (hj : j ≤ L) :
    count bits j ≤ j := by
  unfold count
  calc
    _ ≤ ∑ _i ∈ range j, (1 : ℕ) :=
      Finset.sum_le_sum (fun i hi => hb i ((mem_range.mp hi).trans_le hj))
    _ = j := by simp

theorem hash_le {L j U : ℕ} (bits w0 w1 : ℕ → ℕ)
    (h0 : ∀ i < L, w0 i ≤ U) (h1 : ∀ i < L, w1 i ≤ U) (hj : j ≤ L) :
    hash bits w0 w1 j ≤ j*U := by
  unfold hash
  calc
    _ ≤ ∑ _i ∈ range j, U := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := (mem_range.mp hi).trans_le hj
      split
      · exact h1 i hi'
      · exact h0 i hi'
    _ = j*U := by simp

def roundBody : Stmt :=
  (Stmt.seq (
  .set 9 (M ((Expr.op Op.add (v 0 ) ( v 8)))) ) (Stmt.seq (
  .set 5 ((Expr.op Op.add (v 5 ) ( v 9))) ) (
  .ite ((Cond.eq (v 9 ) ( k 1)))
    ((Stmt.seq (.set 6 ((Expr.op Op.add (v 6 ) ( M ((Expr.op Op.add (v 2 ) ( v 8)))))) ) (
      .set 7 ((Expr.op Op.add (v 7 ) ( M ((Expr.op Op.add (v 1 ) ( v 8)))))))))
    ((Stmt.seq (.set 6 ((Expr.op Op.add (v 6 ) ( M ((Expr.op Op.add (v 1 ) ( v 8)))))) ) (
      .set 7 ((Expr.op Op.add (v 7 ) ( M ((Expr.op Op.add (v 2 ) ( v 8)))))))))
)))

/-- Arguments: Boolean row, zero coefficients, one coefficients, width,
and three-cell output (cardinality, left hash, right hash). -/
def body : Stmt :=
  (Stmt.seq (
  .set 5 (k 0) ) (Stmt.seq (
  .set 6 (k 0) ) (Stmt.seq (
  .set 7 (k 0) ) (Stmt.seq (
  .for 8 (v 3) roundBody ) (Stmt.seq (
  .store (v 4) (v 5) ) (Stmt.seq (
  .store ((Expr.op Op.add (v 4 ) ( k 1))) (v 6) ) (
  .store ((Expr.op Op.add (v 4 ) ( k 2))) (v 7)
)))))))

def time (L : ℕ) : ℕ := 150*L+100
def word (L U : ℕ) : ℕ := (L+1)*(U+1)+1

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain : ℕ} (hmain : P[pMain]? = some body)
    {μ : ℕ → ℤ} {src src0 src1 L dst U : ℕ} (bits w0 w1 : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src+L ≤ lim.space) (hsrc0 : src0+L ≤ lim.space)
    (hsrc1 : src1+L ≤ lim.space) (hdst : dst+3 ≤ lim.space)
    (hword : (word L U : ℤ) ≤ lim.word)
    (hbits : ∀ i < L, μ (src+i) = (bits i : ℤ))
    (hread0 : ∀ i < L, μ (src0+i) = (w0 i : ℤ))
    (hread1 : ∀ i < L, μ (src1+i) = (w1 i : ℤ))
    (hbitBound : ∀ i < L, bits i ≤ 1)
    (hbound0 : ∀ i < L, w0 i ≤ U) (hbound1 : ∀ i < L, w1 i ≤ U) :
    Meets lim P pMain d [src,src0,src1,L,dst] μ (time L) (fun _ ν =>
      ν dst = (count bits L : ℤ) ∧
      ν (dst+1) = (hash bits w0 w1 L : ℤ) ∧
      ν (dst+2) = (hash bits w1 w0 L : ℤ) ∧ SameOutside μ ν dst 3) := by
  have hbudget (x : ℕ) (hx : x ≤ word L U) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have h1 := hbudget 1 (by unfold word; nlinarith)
  have hU := hbudget U (by unfold word; nlinarith)
  have hL := hbudget L (by unfold word; nlinarith)
  have hLU := hbudget (L*U) (by unfold word; nlinarith)
  have hc := count_le bits hbitBound (j := L) le_rfl
  have hl := hash_le bits w0 w1 hbound0 hbound1 (j := L) le_rfl
  have hr := hash_le bits w1 w0 hbound1 hbound0 (j := L) le_rfl
  have hcWord := (Int.ofNat_le.mpr hc).trans hL
  have hlWord := (Int.ofNat_le.mpr hl).trans hLU
  have hrWord := (Int.ofNat_le.mpr hr).trans hLU
  apply Meets.of_body hmain
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  let shape := fun j (σ : State) => ∃ b : ℤ,
    σ = ⟨frame [src,src0,src1,L,dst,count bits j,hash bits w0 w1 j,
      hash bits w1 w0 j,j,b],μ⟩
  refine Ends.pieceThen (Ends.for shape L 142 ?start ?round ?done ?bound
    (Q := shape L) (T := 150*L+6) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?finish
  case start =>
    refine ⟨0,?_⟩
    simp only [count_zero,hash_zero]
    exact congrArg (fun loc => (⟨loc,μ⟩ : State))
      ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
  case round =>
    rintro i _ hi _ ⟨b,rfl⟩
    have hb := hbitBound i hi
    have hbRead := hbits i hi
    have h0 := hread0 i hi
    have h1' := hread1 i hi
    have h0B := hbound0 i hi
    have h1B := hbound1 i hi
    have hc' := count_le bits hbitBound (j := i+1) (by omega)
    have hl' := hash_le bits w0 w1 hbound0 hbound1 (j := i+1) (by omega)
    have hr' := hash_le bits w1 w0 hbound1 hbound0 (j := i+1) (by omega)
    have hcW : (count bits (i+1) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (hc'.trans (by omega))).trans hL
    have hiU : (i+1)*U ≤ L*U := Nat.mul_le_mul_right U (by omega)
    have hlW : (hash bits w0 w1 (i+1) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (hl'.trans hiU)).trans hLU
    have hrW : (hash bits w1 w0 (i+1) : ℤ) ≤ lim.word :=
      (Int.ofNat_le.mpr (hr'.trans hiU)).trans hLU
    have hcCast : (count bits i : ℤ)+(bits i : ℤ) = (count bits (i+1) : ℤ) := by
      rw [count_succ,Nat.cast_add]
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (bits i : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbRead, ]; first | omega | (ring_nf; omega)) | omega | (simp [hbRead] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hbRead] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (count bits (i+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hcCast, ]; first | omega | (ring_nf; omega)) | omega | (simp [hcCast] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hcCast] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((bits i : ℤ)=1) (fun hy => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have he : bits i=1 := by exact_mod_cast hy
      have hlCast : (hash bits w0 w1 i : ℤ)+(w1 i : ℤ) = hash bits w0 w1 (i+1) := by
        rw [hash_succ,if_pos he,Nat.cast_add]
      have hrCast : (hash bits w1 w0 i : ℤ)+(w0 i : ℤ) = hash bits w1 w0 (i+1) := by
        rw [hash_succ,if_pos he,Nat.cast_add]
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (hash bits w0 w1 (i+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1', hlCast, ]; first | omega | (ring_nf; omega)) | omega | (simp [h1', hlCast] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, h1', hlCast] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (hash bits w1 w0 (i+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, hrCast, ]; first | omega | (ring_nf; omega)) | omega | (simp [h0, hrCast] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, h0, hrCast] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp, bits i, by simp [update_frame_setLocal]⟩
    · have he : bits i≠1 := by exact_mod_cast hn
      have hlCast : (hash bits w0 w1 i : ℤ)+(w0 i : ℤ) = hash bits w0 w1 (i+1) := by
        rw [hash_succ,if_neg he,Nat.cast_add]
      have hrCast : (hash bits w1 w0 i : ℤ)+(w1 i : ℤ) = hash bits w1 w0 (i+1) := by
        rw [hash_succ,if_neg he,Nat.cast_add]
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (hash bits w0 w1 (i+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, hlCast, ]; first | omega | (ring_nf; omega)) | omega | (simp [h0, hlCast] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, h0, hlCast] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (hash bits w1 w0 (i+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1', hrCast, ]; first | omega | (ring_nf; omega)) | omega | (simp [h1', hrCast] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, h1', hrCast] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp, bits i, by simp [update_frame_setLocal]⟩
  case done =>
    intro σ hi hshape
    exact hshape
  case bound =>
    rintro i _ hi _ ⟨b,rfl⟩
    simp
  case finish =>
    rintro _ ⟨b,rfl⟩
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst (count bits L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+1) (hash bits w0 w1 L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+2) (hash bits w1 w0 L : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,by simp,by simp,?_⟩
    intro a ha
    simp only [Function.update_of_ne (show a ≠ dst+2 by omega),
      Function.update_of_ne (show a ≠ dst+1 by omega),
      Function.update_of_ne (show a ≠ dst by omega)]

def program : Program := [body]

end ThreeSum.LightSourceRowScan
end

section
/-! unit: Submission.ThreeSum.LightSourceFlagTest (from Submission/Submission/ThreeSum/LightSourceFlagTest.lean) -/

/-! # Independent cardinality-and-bucket trimming test -/

namespace ThreeSum.LightSourceFlagTest

open Light

def flag (card required count cap : ℕ) : ℕ :=
  if card=required ∧ count≤cap then 1 else 0

theorem flag_le (card required count cap : ℕ) : flag card required count cap ≤ 1 := by
  unfold flag
  split <;> omega

theorem flag_eq_one (card required count cap : ℕ) :
    flag card required count cap=1 ↔ card=required ∧ count≤cap := by
  unfold flag
  split <;> simp_all

def body : Stmt :=
  .ite ((Cond.eq (v 0 ) ( v 1)))
    (.ite ((Cond.le (v 2 ) ( v 3))) (.set 0 (k 1)) (.set 0 (k 0)))
    (.set 0 (k 0))

def time : ℕ := 25

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {p card required count cap : ℕ} (hp : P[p]? = some body) (μ : ℕ → ℤ)
    (hword : ((card+required+count+cap+2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [card,required,count,cap] μ time
      (fun r ν => r = (flag card required count cap : ℤ) ∧ ν=μ) := by
  apply Meets.of_body hp
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((card : ℤ)=(required : ℤ)) (fun hc => ?_) (fun hn => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
  · have he : card=required := by exact_mod_cast hc
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.iteIffThen ((count : ℤ)≤(cap : ℤ)) (fun ht => ?_) (fun hnt => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
    · have hle : count≤cap := by exact_mod_cast ht
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 1 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [flag,he,hle],rfl⟩
    · have hle : ¬count≤cap := by exact_mod_cast hnt
      (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
      exact ⟨by simp [flag,he,hle],rfl⟩
  · have he : card≠required := by exact_mod_cast hn
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 0 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    exact ⟨by simp [flag,he],rfl⟩

def program : Program := [body]

end ThreeSum.LightSourceFlagTest
end

section
/-! unit: Submission.ThreeSum.LightSourceRowFlag (from Submission/Submission/ThreeSum/LightSourceRowFlag.lean) -/

/-!
# Constructing both independent trimming flags for one block row

The program counts and hashes the actual Boolean row, reduces both local
hashes, reads the selected map's retained bucket tables, and independently
tests the two endpoint buckets. The cardinality test is performed for both
orientations, with no disjoint-pair or shared trimming assumption.
-/

namespace ThreeSum.LightSourceRowFlag

open Light

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def flag (L h p cap : ℕ) (bits w0 w1 hist : ℕ → ℕ) : ℕ :=
  LightSourceFlagTest.flag (LightSourceRowScan.count bits L) h
    (hist (LightResidues.residue p 1 (LightSourceRowScan.hash bits w0 w1 L : ℤ))) cap

theorem flag_le (L h p cap : ℕ) (bits w0 w1 hist : ℕ → ℕ) :
    flag L h p cap bits w0 w1 hist ≤ 1 := LightSourceFlagTest.flag_le ..

/-- Arguments: Boolean row, coefficient-zero, coefficient-one, width,
required cardinality, left and right bucket tables, local modulus, cap,
two-cell flag output, and reusable scratch. -/
def body (pRow pEmod pFlag : ℕ) : Stmt :=
  (Stmt.seq (
  .call pRow [v 0,v 1,v 2,v 3,v 10] 11 ) (Stmt.seq (
  .call pEmod [M ((Expr.op Op.add (v 10 ) ( k 1))),v 7,(Expr.op Op.add (v 10 ) ( k 3))] 12 ) (Stmt.seq (
  .call pEmod [M ((Expr.op Op.add (v 10 ) ( k 2))),v 7,(Expr.op Op.add (v 10 ) ( k 3))] 13 ) (Stmt.seq (
  .call pFlag [M (v 10),v 4,M ((Expr.op Op.add (v 5 ) ( v 12))),v 8] 14 ) (Stmt.seq (
  .call pFlag [M (v 10),v 4,M ((Expr.op Op.add (v 6 ) ( v 13))),v 8] 15 ) (Stmt.seq (
  .store (v 9) (v 14) ) (
  .store ((Expr.op Op.add (v 9 ) ( k 1))) (v 15)
)))))))

def time (L U : ℕ) : ℕ := LightSourceRowScan.time L+
  2*LightResidues.residueBudget (L*U)+2*LightSourceFlagTest.time+160

def word (L p U V cap : ℕ) : ℕ := LightSourceRowScan.word L U+
  4*(L*U)+4*p+16+2*L+V+cap+2

def space (work L U : ℕ) : ℕ := work+3+(Nat.log 2 (L*U+1)+2)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pRow pEmod pFlag : ℕ}
    (hmain : P[pMain]? = some (body pRow pEmod pFlag))
    (hrow : P[pRow]? = some LightSourceRowScan.body)
    (hem : P[pEmod]? = some emodBody)
    (hflag : P[pFlag]? = some LightSourceFlagTest.body)
    {μ : ℕ → ℤ} {src src0 src1 L h histL histR p cap dst work U V : ℕ}
    (bits w0 w1 leftCount rightCount : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth) (hp : 0 < p) (hh : h ≤ L)
    (hsrc : src+L ≤ work) (hsrc0 : src0+L ≤ work) (hsrc1 : src1+L ≤ work)
    (hleft : histL+p ≤ work) (hright : histR+p ≤ work) (hdst : dst+2 ≤ work)
    (hspace : space work L U ≤ lim.space) (hword : (word L p U V cap : ℤ) ≤ lim.word)
    (hbits : ∀ i < L, μ (src+i) = (bits i : ℤ))
    (hread0 : ∀ i < L, μ (src0+i) = (w0 i : ℤ))
    (hread1 : ∀ i < L, μ (src1+i) = (w1 i : ℤ))
    (hbitBound : ∀ i < L, bits i ≤ 1)
    (hbound0 : ∀ i < L, w0 i ≤ U) (hbound1 : ∀ i < L, w1 i ≤ U)
    (hcountL : ∀ r < p, μ (histL+r) = (leftCount r : ℤ))
    (hcountR : ∀ r < p, μ (histR+r) = (rightCount r : ℤ))
    (hcountBoundL : ∀ r < p, leftCount r ≤ V)
    (hcountBoundR : ∀ r < p, rightCount r ≤ V) :
    Meets lim P pMain d [src,src0,src1,L,h,histL,histR,p,cap,dst,work] μ (time L U)
      (fun _ ν => ν dst = (flag L h p cap bits w0 w1 leftCount : ℤ) ∧
        ν (dst+1) = (flag L h p cap bits w1 w0 rightCount : ℤ) ∧
        KeptBut μ ν work dst 2) := by
  have hsp : work+3+(Nat.log 2 (L*U+1)+2) ≤ lim.space := hspace
  have hbudget (x : ℕ) (hx : x ≤ word L p U V cap) : (x : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hx).trans hword
  have hrowWord := hbudget (LightSourceRowScan.word L U) (by unfold word; omega)
  have hemWord : (4*(L*U : ℕ)+4*p+16 : ℤ) ≤ lim.word := by
    have hh := hbudget (4*(L*U)+4*p+16) (by unfold word; omega)
    exact_mod_cast hh
  have hpre : Emod.Pre lim p (L*U) (work+3) := ⟨hp,hw,hemWord,hsp⟩
  have hcBound := LightSourceRowScan.count_le bits hbitBound (j := L) le_rfl
  have hlBound := LightSourceRowScan.hash_le bits w0 w1 hbound0 hbound1 (j := L) le_rfl
  have hrBound := LightSourceRowScan.hash_le bits w1 w0 hbound1 hbound0 (j := L) le_rfl
  have hlAbs : |(LightSourceRowScan.hash bits w0 w1 L : ℤ)| ≤ ((L*U : ℕ) : ℤ) := by
    rw [Int.abs_natCast]
    exact Int.ofNat_le.mpr hlBound
  have hrAbs : |(LightSourceRowScan.hash bits w1 w0 L : ℤ)| ≤ ((L*U : ℕ) : ℤ) := by
    rw [Int.abs_natCast]
    exact Int.ofNat_le.mpr hrBound
  have htimeL := LightResidues.emodTime_le (p := p) hlAbs
  have htimeR := LightResidues.emodTime_le (p := p) hrAbs
  unfold emodTime LightResidues.residueBudget at htimeL htimeR
  simp only [Int.natAbs_natCast] at htimeL htimeR
  have hlog : Nat.log 2 (1+L*U) = Nat.log 2 (L*U+1) := by rw [Nat.add_comm]
  have hlLt := LightResidues.residue_lt hp 1 (LightSourceRowScan.hash bits w0 w1 L : ℤ)
  have hrLt := LightResidues.residue_lt hp 1 (LightSourceRowScan.hash bits w1 w0 L : ℤ)
  have hlCast := LightResidues.residue_cast hp 1 (LightSourceRowScan.hash bits w0 w1 L : ℤ)
  have hrCast := LightResidues.residue_cast hp 1 (LightSourceRowScan.hash bits w1 w0 L : ℤ)
  simp only [one_mul] at hlCast hrCast
  apply Meets.of_body hmain
  unfold body time
  have hr := LightSourceRowScan.meets (d := d+1) (μ := μ) (src := src)
    (src0 := src0) (src1 := src1) (L := L) (dst := work) (U := U)
    hrow bits w0 w1 hw (by omega) (by omega) (by omega) (by omega) hrowWord
    hbits hread0 hread1 hbitBound hbound0 hbound1
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hr _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hr ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> omega)
      on_goal -1 => (rintro q ν₁ ⟨cardRead,leftRead,rightRead,kept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((emod_meets (x := (LightSourceRowScan.hash bits w0 w1 L : ℤ)) hem hpre hlAbs) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (emod_meets (x := (LightSourceRowScan.hash bits w0 w1 L : ℤ)) hem hpre hlAbs) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, leftRead, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [leftRead, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, leftRead, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> omega)
      on_goal -1 => (rintro l ν₂ ⟨lResult,kept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  rw [← hlCast] at lResult
  subst l
  have rightRead₂ : ν₂ (work+2) = (LightSourceRowScan.hash bits w1 w0 L : ℤ) :=
    (kept₂ _ (by omega)).trans rightRead
  have rightAddr : ((work : ℤ)+2).toNat = work+2 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using (Int.toNat_natCast (work+2))
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((emod_meets (x := (LightSourceRowScan.hash bits w1 w0 L : ℤ)) hem hpre hrAbs) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (emod_meets (x := (LightSourceRowScan.hash bits w1 w0 L : ℤ)) hem hpre hrAbs) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, rightRead₂, rightAddr, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [rightRead₂, rightAddr, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, rightRead₂, rightAddr, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> omega)
      on_goal -1 => (rintro r ν₃ ⟨rResult,kept₃⟩; try with_unfolding_none refine Ends.skip ?_))
  rw [← hrCast] at rResult
  subst r
  have cardRead₃ : ν₃ work = (LightSourceRowScan.count bits L : ℤ) :=
    (kept₃ _ (by omega)).trans ((kept₂ _ (by omega)).trans cardRead)
  have countLRead : ν₃ (histL+LightResidues.residue p 1
      (LightSourceRowScan.hash bits w0 w1 L : ℤ)) =
      (leftCount (LightResidues.residue p 1 (LightSourceRowScan.hash bits w0 w1 L : ℤ)) : ℤ) :=
    (kept₃ _ (by omega)).trans ((kept₂ _ (by omega)).trans
      ((kept₁ _ (Or.inl (by omega))).trans (hcountL _ hlLt)))
  have countRRead : ν₃ (histR+LightResidues.residue p 1
      (LightSourceRowScan.hash bits w1 w0 L : ℤ)) =
      (rightCount (LightResidues.residue p 1 (LightSourceRowScan.hash bits w1 w0 L : ℤ)) : ℤ) :=
    (kept₃ _ (by omega)).trans ((kept₂ _ (by omega)).trans
      ((kept₁ _ (Or.inl (by omega))).trans (hcountR _ hrLt)))
  have hflagWordL := hbudget (LightSourceRowScan.count bits L+h+
    leftCount (LightResidues.residue p 1 (LightSourceRowScan.hash bits w0 w1 L : ℤ))+cap+2)
    (by have := hcountBoundL _ hlLt; unfold word; omega)
  have hflagWordR := hbudget (LightSourceRowScan.count bits L+h+
    rightCount (LightResidues.residue p 1 (LightSourceRowScan.hash bits w1 w0 L : ℤ))+cap+2)
    (by have := hcountBoundR _ hrLt; unfold word; omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightSourceFlagTest.meets (d := d+1) hflag ν₃ hflagWordL) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightSourceFlagTest.meets (d := d+1) hflag ν₃ hflagWordL) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cardRead₃, countLRead, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [cardRead₃, countLRead, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, cardRead₃, countLRead, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> omega)
      on_goal -1 => (rintro fl ν₄ ⟨flResult,hmem₄⟩; try with_unfolding_none refine Ends.skip ?_))
  subst ν₄
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen ((LightSourceFlagTest.meets (d := d+1) hflag ν₃ hflagWordR) _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen (LightSourceFlagTest.meets (d := d+1) hflag ν₃ hflagWordR) ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cardRead₃, countRRead, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [cardRead₃, countRRead, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, cardRead₃, countRRead, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> omega)
      on_goal -1 => (rintro fr ν₅ ⟨frResult,hmem₅⟩; try with_unfolding_none refine Ends.skip ?_))
  subst ν₅
  have flEq : fl = (flag L h p cap bits w0 w1 leftCount : ℤ) := flResult
  have frEq : fr = (flag L h p cap bits w1 w0 rightCount : ℤ) := frResult
  have flBound := flag_le L h p cap bits w0 w1 leftCount
  have frBound := flag_le L h p cap bits w1 w0 rightCount
  have h1 := hbudget 1 (by unfold word; omega)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst (flag L h p cap bits w0 w1 leftCount : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, flEq, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [flEq, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, flEq, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+1) (flag L h p cap bits w1 w0 rightCount : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, frEq, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [frEq, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, frEq, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine ⟨by simp,by simp,?_⟩
  intro a ⟨ha,hout⟩
  simp only [Function.update_of_ne (show a ≠ dst+1 by omega),
    Function.update_of_ne (show a ≠ dst by omega)]
  exact (kept₃ a (by omega)).trans ((kept₂ a (by omega)).trans (kept₁ a (Or.inl ha)))

def program : Program :=
  [body 1 2 3,LightSourceRowScan.body,emodBody,LightSourceFlagTest.body]

theorem time_bound (L U : ℕ) :
    time L U ≤ 150*L+464*(Nat.log 2 (L*U+1)+1) := by
  unfold time LightSourceRowScan.time LightResidues.residueBudget LightSourceFlagTest.time
  nlinarith

end ThreeSum.LightSourceRowFlag
end

section
/-! unit: Submission.ThreeSum.SourceFlagProduct (from Submission/Submission/ThreeSum/SourceFlagProduct.lean) -/

/-! # Conjunction represented by the product of independently computed flags -/

namespace ThreeSum.SourceFlagProduct

open Finset
open scoped BigOperators

def product (flag : ℕ → ℕ) (n : ℕ) : ℕ := ∏ i ∈ range n, flag i

@[simp] theorem product_zero (flag : ℕ → ℕ) : product flag 0=1 := by simp [product]

theorem product_succ (flag : ℕ → ℕ) (n : ℕ) :
    product flag (n+1)=product flag n*flag n := Finset.prod_range_succ _ _

theorem product_le {n j : ℕ} (flag : ℕ → ℕ)
    (hflag : ∀ i < n, flag i ≤ 1) (hj : j ≤ n) : product flag j ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [product_succ]
    exact (Nat.mul_le_mul (ih (by omega)) (hflag j (by omega))).trans (by decide)

theorem product_eq_one_iff (flag : ℕ → ℕ) (n : ℕ) :
    product flag n=1 ↔ ∀ i < n, flag i=1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [product_succ,mul_eq_one,ih]
    constructor
    · rintro ⟨hprev,hn⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hprev i hi
      · exact hn
    · intro hall
      exact ⟨fun i hi => hall i (by omega),hall n (by omega)⟩

theorem product_eq_indicator (flag : ℕ → ℕ) (n : ℕ) (p : Prop) [Decidable p]
    (hflag : ∀ i < n, flag i ≤ 1) (hp : (∀ i < n, flag i=1) ↔ p) :
    product flag n = if p then 1 else 0 := by
  have he := (product_eq_one_iff flag n).trans hp
  have hle := product_le flag hflag le_rfl
  by_cases hh : p
  · simp only [hh,ite_true]
    exact he.mpr hh
  · simp only [hh,ite_false]
    have hn : product flag n≠1 := fun h => hh (he.mp h)
    omega

end ThreeSum.SourceFlagProduct
end

section
/-! unit: Submission.ThreeSum.LightSourceTrim (from Submission/Submission/ThreeSum/LightSourceTrim.lean) -/

/-!
# Independent endpoint trimming across all selected blocks

The loop reads each occurrence index and its exact selected-candidate index,
then calls the concrete row flag constructor on the corresponding map and
retained bucket tables. The product of the independent Boolean flags is
written in each orientation. Input Boolean rows and tables are preserved.
-/

namespace ThreeSum.LightSourceTrim

open Light SourceFlagProduct

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

def rowFlag (L h p cap : ℕ) (sel candidate bits : ℕ → ℕ)
    (w0 w1 counts : ℕ → ℕ → ℕ) (j : ℕ) : ℕ :=
  LightSourceRowFlag.flag L h p cap (fun a => bits (j*L+a))
    (w0 (sel j)) (w1 (sel j)) (counts (candidate (sel j)))

theorem rowFlag_le (L h p cap : ℕ) (sel candidate bits : ℕ → ℕ)
    (w0 w1 counts : ℕ → ℕ → ℕ) (j : ℕ) :
    rowFlag L h p cap sel candidate bits w0 w1 counts j ≤ 1 :=
  LightSourceRowFlag.flag_le ..

def roundBody (pRowFlag : ℕ) : Stmt :=
  (Stmt.seq (
  .call pRowFlag [(Expr.op Op.add (v 10 ) ( (Expr.op Op.mul (v 16 ) ( v 1)))),
    (Expr.op Op.add (
    v 6 ) ( (Expr.op Op.mul (Expr.op Op.mul (k 2 ) ( v 1 )) ( M ((Expr.op Op.add (v 5 ) ( v 16))))))),
    (Expr.op Op.add (Expr.op Op.add (
    v 6 ) ( (Expr.op Op.mul (Expr.op Op.mul (k 2 ) ( v 1 )) ( M ((Expr.op Op.add (v 5 ) ( v 16))))) )) ( v 1)),
    v 1,v 2,
    (Expr.op Op.add (
    v 8 ) ( (Expr.op Op.mul (M ((Expr.op Op.add (v 7 ) ( M ((Expr.op Op.add (v 5 ) ( v 16)))))) ) ( v 3)))),
    (Expr.op Op.add (
    v 9 ) ( (Expr.op Op.mul (M ((Expr.op Op.add (v 7 ) ( M ((Expr.op Op.add (v 5 ) ( v 16)))))) ) ( v 3)))),
    v 3,v 4,v 11,v 12] 17 ) (Stmt.seq (
  .set 14 ((Expr.op Op.mul (v 14 ) ( M (v 11)))) ) (
  .set 15 ((Expr.op Op.mul (v 15 ) ( M ((Expr.op Op.add (v 11 ) ( k 1))))))
)))

/-- Arguments: block count, width, required row size, modulus, cap,
occurrence indices, selected-map coefficient rows, occurrence-to-candidate
indices, both candidate bucket tables, Boolean rows, two-cell row scratch,
remainder scratch, and two-cell final output. -/
def body (pRowFlag : ℕ) : Stmt :=
  (Stmt.seq (
  .set 14 (k 1) ) (Stmt.seq (
  .set 15 (k 1) ) (Stmt.seq (
  .for 16 (v 0) (roundBody pRowFlag) ) (Stmt.seq (
  .store (v 13) (v 14) ) (
  .store ((Expr.op Op.add (v 13 ) ( k 1))) (v 15)
)))))

def time (J L U : ℕ) : ℕ := J*(LightSourceRowFlag.time L U+250)+100

structure Procs (P : Program) (pMain : ℕ) where
  pRowFlag : ℕ
  pRow : ℕ
  pEmod : ℕ
  pFlag : ℕ
  rowFlagDef : P[pRowFlag]? = some (LightSourceRowFlag.body pRow pEmod pFlag)
  row : P[pRow]? = some LightSourceRowScan.body
  emod : P[pEmod]? = some emodBody
  flag : P[pFlag]? = some LightSourceFlagTest.body
  main : P[pMain]? = some (body pRowFlag)

def Inv (μ : ℕ → ℤ) (J L h p cap occ maps candidates histL histR bitBase rowOut work dst : ℕ)
    (sel candidate bits : ℕ → ℕ) (w0 w1 leftCount rightCount : ℕ → ℕ → ℕ)
    (j : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame [J,L,h,p,cap,occ,maps,candidates,histL,histR,bitBase,rowOut,work,dst,
      product (rowFlag L h p cap sel candidate bits w0 w1 leftCount) j,
      product (rowFlag L h p cap sel candidate bits w1 w0 rightCount) j,j,r],ν⟩ ∧
    Kept μ ν rowOut

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {J L h p cap occ maps candidates histL histR bitBase rowOut work dst U V M K : ℕ}
    (sel candidate bits : ℕ → ℕ) (w0 w1 leftCount rightCount : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hp : 0 < p) (hh : h ≤ L)
    (hocc : occ+J ≤ rowOut) (hmaps : maps+2*L*M ≤ rowOut)
    (hcandidates : candidates+M ≤ rowOut)
    (hleft : histL+K*p ≤ rowOut) (hright : histR+K*p ≤ rowOut)
    (hbits : bitBase+J*L ≤ rowOut) (hrowOut : rowOut+2 ≤ work) (hdst : dst+2 ≤ rowOut)
    (hspace : LightSourceRowFlag.space work L U ≤ lim.space)
    (hword : (LightSourceRowFlag.word L p U V cap : ℤ) ≤ lim.word)
    (hsel : ∀ j < J, sel j < M) (hcandidate : ∀ s < M, candidate s < K)
    (hoccRead : ∀ j < J, μ (occ+j) = (sel j : ℤ))
    (hcandidateRead : ∀ s < M, μ (candidates+s) = (candidate s : ℤ))
    (hbitsRead : ∀ i < J*L, μ (bitBase+i) = (bits i : ℤ))
    (hbitBound : ∀ i < J*L, bits i ≤ 1)
    (hread0 : ∀ s < M, ∀ a < L, μ (maps+2*L*s+a) = (w0 s a : ℤ))
    (hread1 : ∀ s < M, ∀ a < L, μ (maps+2*L*s+L+a) = (w1 s a : ℤ))
    (hbound0 : ∀ s < M, ∀ a < L, w0 s a ≤ U)
    (hbound1 : ∀ s < M, ∀ a < L, w1 s a ≤ U)
    (hcountL : ∀ k < K, ∀ r < p, μ (histL+k*p+r) = (leftCount k r : ℤ))
    (hcountR : ∀ k < K, ∀ r < p, μ (histR+k*p+r) = (rightCount k r : ℤ))
    (hcountBoundL : ∀ k < K, ∀ r < p, leftCount k r ≤ V)
    (hcountBoundR : ∀ k < K, ∀ r < p, rightCount k r ≤ V) :
    Meets lim P pMain d
      [J,L,h,p,cap,occ,maps,candidates,histL,histR,bitBase,rowOut,work,dst]
      μ (time J L U) (fun _ ν =>
        ν dst = (product (rowFlag L h p cap sel candidate bits w0 w1 leftCount) J : ℤ) ∧
        ν (dst+1) = (product (rowFlag L h p cap sel candidate bits w1 w0 rightCount) J : ℤ) ∧
        KeptBut μ ν rowOut dst 2) := by
  have hspace' : work+3+(Nat.log 2 (L*U+1)+2) ≤ lim.space := hspace
  have h1 : (1 : ℤ) ≤ lim.word := by
    have hh : 1 ≤ LightSourceRowFlag.word L p U V cap := by
      unfold LightSourceRowFlag.word
      omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hleftFlag (j : ℕ) :
      rowFlag L h p cap sel candidate bits w0 w1 leftCount j ≤ 1 := rowFlag_le ..
  have hrightFlag (j : ℕ) :
      rowFlag L h p cap sel candidate bits w1 w0 rightCount j ≤ 1 := rowFlag_le ..
  have hleftPrefix (j : ℕ) :
      product (rowFlag L h p cap sel candidate bits w0 w1 leftCount) j ≤ 1 :=
    product_le _ (n := j) (fun i _ => hleftFlag i) le_rfl
  have hrightPrefix (j : ℕ) :
      product (rowFlag L h p cap sel candidate bits w1 w0 rightCount) j ≤ 1 :=
    product_le _ (n := j) (fun i _ => hrightFlag i) le_rfl
  apply Meets.of_body S.main
  unfold body time
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 1 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen 1 ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
  refine Ends.pieceThen (Ends.for
    (Inv μ J L h p cap occ maps candidates histL histR bitBase rowOut work dst
      sel candidate bits w0 w1 leftCount rightCount) J (LightSourceRowFlag.time L U+242)
    ?start ?round ?done ?bound
    (Q := Inv μ J L h p cap occ maps candidates histL histR bitBase rowOut work dst
      sel candidate bits w0 w1 leftCount rightCount J)
    (T := J*(LightSourceRowFlag.time L U+250)+6) (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))) ?finish
  case start =>
    refine ⟨0,μ,?_,fun _ _ => rfl⟩
    simp only [product_zero]
    exact congrArg (fun loc => (⟨loc,μ⟩ : State))
      ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
  case round =>
    rintro j _ hj _ ⟨r,ν,rfl,kept⟩
    have hs := hsel j hj
    have hk := hcandidate (sel j) hs
    have hocc' : ν (occ+j) = (sel j : ℤ) :=
      (kept _ (by omega)).trans (hoccRead j hj)
    have hcan' : ν (candidates+sel j) = (candidate (sel j) : ℤ) :=
      (kept _ (by omega)).trans (hcandidateRead (sel j) hs)
    have hbEnd : j*L+L ≤ J*L := by
      have hh := Nat.mul_le_mul_right L (show j+1 ≤ J by omega)
      simpa only [Nat.succ_mul] using hh
    have hmEnd : 2*L*sel j+L+L ≤ 2*L*M := by
      have hh := Nat.mul_le_mul_left (2*L) (show sel j+1 ≤ M by omega)
      nlinarith
    have htEnd : candidate (sel j)*p+p ≤ K*p := by
      have hh := Nat.mul_le_mul_right p (show candidate (sel j)+1 ≤ K by omega)
      simpa only [Nat.succ_mul] using hh
    have hdoubleNonneg : (0 : ℤ) ≤ 2*(L : ℤ) := by positivity
    have hdoubleWord : 2*(L : ℤ) ≤ lim.word := by
      have hm : 2*L ≤ 2*L*M := Nat.le_mul_of_pos_right _ (by omega)
      exact (by exact_mod_cast (show 2*L ≤ lim.space by omega) :
        2*(L : ℤ) ≤ lim.space).trans hw
    have hmapNonneg : (0 : ℤ) ≤ 2*(L : ℤ)*(sel j : ℤ) := by positivity
    have hmapWord : 2*(L : ℤ)*(sel j : ℤ) ≤ lim.word := by
      exact (by exact_mod_cast (show 2*L*sel j ≤ lim.space by omega) :
        2*(L : ℤ)*(sel j : ℤ) ≤ lim.space).trans hw
    have hmapEndZ : (maps : ℤ)+2*(L : ℤ)*(sel j : ℤ)+(L : ℤ)+(L : ℤ) ≤ rowOut := by
      exact_mod_cast (show maps+2*L*sel j+L+L ≤ rowOut by omega)
    have hbRead : ∀ a < L, ν (bitBase+j*L+a) = (bits (j*L+a) : ℤ) := by
      intro a ha
      exact (kept _ (by omega)).trans (by simpa only [Nat.add_assoc] using hbitsRead (j*L+a) (by omega))
    have hw0 : ∀ a < L, ν (maps+2*L*sel j+a) = (w0 (sel j) a : ℤ) := by
      intro a ha
      exact (kept _ (by omega)).trans (hread0 (sel j) hs a ha)
    have hw1 : ∀ a < L, ν (maps+2*L*sel j+L+a) = (w1 (sel j) a : ℤ) := by
      intro a ha
      exact (kept _ (by omega)).trans (hread1 (sel j) hs a ha)
    have hcL : ∀ r < p, ν (histL+candidate (sel j)*p+r) =
        (leftCount (candidate (sel j)) r : ℤ) := by
      intro r hr
      exact (kept _ (by omega)).trans (hcountL _ hk r hr)
    have hcR : ∀ r < p, ν (histR+candidate (sel j)*p+r) =
        (rightCount (candidate (sel j)) r : ℤ) := by
      intro r hr
      exact (kept _ (by omega)).trans (hcountR _ hk r hr)
    have hrow := LightSourceRowFlag.meets (d := d+1) (μ := ν)
      (src := bitBase+j*L) (src0 := maps+2*L*sel j) (src1 := maps+2*L*sel j+L)
      (L := L) (h := h) (histL := histL+candidate (sel j)*p)
      (histR := histR+candidate (sel j)*p) (p := p) (cap := cap)
      (dst := rowOut) (work := work) (U := U) (V := V)
      S.rowFlagDef S.row S.emod S.flag (fun a => bits (j*L+a))
      (w0 (sel j)) (w1 (sel j)) (leftCount (candidate (sel j))) (rightCount (candidate (sel j)))
      hw (by omega) hp hh (by omega) (by omega) (by omega) (by omega) (by omega) hrowOut
      hspace hword hbRead hw0 hw1 (fun a ha => hbitBound (j*L+a) (by omega))
      (hbound0 (sel j) hs) (hbound1 (sel j) hs)
      hcL hcR (hcountBoundL _ hk) (hcountBoundR _ hk)
    unfold roundBody
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrow _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrow ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hocc', hcan', LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hocc', hcan', LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hocc', hcan', LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> omega)
      on_goal -1 => (rintro q ν₁ ⟨leftRead,rightRead,hkeep⟩; try with_unfolding_none refine Ends.skip ?_))
    have hlRead : ν₁ rowOut = (rowFlag L h p cap sel candidate bits w0 w1 leftCount j : ℤ) := leftRead
    have hrRead : ν₁ (rowOut+1) = (rowFlag L h p cap sel candidate bits w1 w0 rightCount j : ℤ) := rightRead
    have hlB := hleftPrefix (j+1)
    have hrB := hrightPrefix (j+1)
    have hlCast : (product (rowFlag L h p cap sel candidate bits w0 w1 leftCount) j : ℤ)*
        (rowFlag L h p cap sel candidate bits w0 w1 leftCount j : ℤ) =
        (product (rowFlag L h p cap sel candidate bits w0 w1 leftCount) (j+1) : ℤ) := by
      rw [product_succ,Nat.cast_mul]
    have hrCast : (product (rowFlag L h p cap sel candidate bits w1 w0 rightCount) j : ℤ)*
        (rowFlag L h p cap sel candidate bits w1 w0 rightCount j : ℤ) =
        (product (rowFlag L h p cap sel candidate bits w1 w0 rightCount) (j+1) : ℤ) := by
      rw [product_succ,Nat.cast_mul]
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (product (rowFlag L h p cap sel candidate bits w0 w1 leftCount) (j+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlRead, hlCast, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hlRead, hlCast, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hlRead, hlCast, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.setToThen (product (rowFlag L h p cap sel candidate bits w1 w0 rightCount) (j+1) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hrRead, hrCast, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hrRead, hrCast, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hrRead, hrCast, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,q,ν₁,by simp [update_frame_setLocal],?_⟩
    intro a ha
    exact (hkeep a ⟨by omega,Or.inl ha⟩).trans (kept a ha)
  case done =>
    intro σ hj hshape
    exact hshape
  case bound =>
    rintro j _ hj _ ⟨r,ν,rfl,_⟩
    simp
  case finish =>
    rintro _ ⟨r,ν,rfl,kept⟩
    have hl := hleftPrefix J
    have hr := hrightPrefix J
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen dst (product (rowFlag L h p cap sel candidate bits w0 w1 leftCount) J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+1) (product (rowFlag L h p cap sel candidate bits w1 w0 rightCount) J : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,by simp,?_⟩
    intro a ⟨ha,hout⟩
    simp only [Function.update_of_ne (show a ≠ dst+1 by omega),
      Function.update_of_ne (show a ≠ dst by omega)]
    exact kept a ha

def program : Program :=
  [body 1,LightSourceRowFlag.body 2 3 4,LightSourceRowScan.body,emodBody,LightSourceFlagTest.body]

def programProcs : Procs program 0 := ⟨1,2,3,4,rfl,rfl,rfl,rfl,rfl⟩

theorem time_bound (J L U : ℕ) :
    time J L U ≤ J*(150*L+464*(Nat.log 2 (L*U+1)+1)+250)+100 := by
  have hh := LightSourceRowFlag.time_bound L U
  unfold time
  exact Nat.add_le_add_right (Nat.mul_le_mul_left J (Nat.add_le_add_right hh 250)) 100

end ThreeSum.LightSourceTrim
end

section
/-! unit: Submission.ThreeSum.LightSourceMaskFlags (from Submission/Submission/ThreeSum/LightSourceMaskFlags.lean) -/

/-!
# Constructing independent endpoint flags directly from a global mask

The fixed program creates its own powers and Boolean coordinate row, then
performs the actual selected-block trimming scan. There is no Boolean-bit or
trim-flag oracle in the contract.
-/

namespace ThreeSum.LightSourceMaskFlags

open Light SourceFlagProduct

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

/-- Arguments: block count, width, row size, local modulus, cap, occurrence
indices, schedule coefficients, occurrence-to-candidate indices, both
candidate histograms, global mask, output, bit scratch, row scratch,
and reusable arithmetic scratch. -/
def body (pBits pTrim : ℕ) : Stmt :=
  (Stmt.seq (
  .call pBits [(Expr.op Op.mul (v 0 ) ( v 1)),v 10,v 12,v 14] 15 ) (
  .call pTrim [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 12,v 13,v 14,v 11] 15
))

def time (J L U : ℕ) : ℕ := LightMaskBits.time (J*L)+LightSourceTrim.time J L U+100

def word (J L p U V cap : ℕ) : ℕ := 2^(J*L+1)+LightSourceRowFlag.word L p U V cap

def space (work J L U : ℕ) : ℕ :=
  work+max (J*L+1) (3+(Nat.log 2 (L*U+1)+2))

structure Procs (P : Program) (pMain : ℕ) where
  pBits : ℕ
  pPowers : ℕ
  pErase : ℕ
  pTrim : ℕ
  bits : P[pBits]? = some (LightMaskBits.body pPowers pErase)
  powers : P[pPowers]? = some powTableBody
  erase : P[pErase]? = some (LightMaskErase.body pErase)
  trim : LightSourceTrim.Procs P pTrim
  main : P[pMain]? = some (body pBits pTrim)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {J L h p cap occ maps candidates histL histR mask dst bitBase rowOut work U V M K : ℕ}
    (sel candidate : ℕ → ℕ) (w0 w1 leftCount rightCount : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*L+3 ≤ lim.depth)
    (hp : 0 < p) (hh : h ≤ L)
    (hocc : occ+J ≤ bitBase) (hmaps : maps+2*L*M ≤ bitBase)
    (hcandidates : candidates+M ≤ bitBase)
    (hleft : histL+K*p ≤ bitBase) (hright : histR+K*p ≤ bitBase)
    (hdst : dst+2 ≤ bitBase) (hbits : bitBase+J*L ≤ rowOut) (hrowOut : rowOut+2 ≤ work)
    (hspace : space work J L U ≤ lim.space)
    (hword : (word J L p U V cap : ℤ) ≤ lim.word) (hmask : mask < 2^(J*L))
    (hsel : ∀ j < J, sel j < M) (hcandidate : ∀ s < M, candidate s < K)
    (hoccRead : ∀ j < J, μ (occ+j) = (sel j : ℤ))
    (hcandidateRead : ∀ s < M, μ (candidates+s) = (candidate s : ℤ))
    (hread0 : ∀ s < M, ∀ a < L, μ (maps+2*L*s+a) = (w0 s a : ℤ))
    (hread1 : ∀ s < M, ∀ a < L, μ (maps+2*L*s+L+a) = (w1 s a : ℤ))
    (hbound0 : ∀ s < M, ∀ a < L, w0 s a ≤ U)
    (hbound1 : ∀ s < M, ∀ a < L, w1 s a ≤ U)
    (hcountL : ∀ k < K, ∀ r < p, μ (histL+k*p+r) = (leftCount k r : ℤ))
    (hcountR : ∀ k < K, ∀ r < p, μ (histR+k*p+r) = (rightCount k r : ℤ))
    (hcountBoundL : ∀ k < K, ∀ r < p, leftCount k r ≤ V)
    (hcountBoundR : ∀ k < K, ∀ r < p, rightCount k r ≤ V) :
    Meets lim P pMain d
      [J,L,h,p,cap,occ,maps,candidates,histL,histR,mask,dst,bitBase,rowOut,work]
      μ (time J L U) (fun _ ν =>
        ν dst = (product (LightSourceTrim.rowFlag L h p cap sel candidate
          (LightMaskBits.bit (J*L) mask) w0 w1 leftCount) J : ℤ) ∧
        ν (dst+1) = (product (LightSourceTrim.rowFlag L h p cap sel candidate
          (LightMaskBits.bit (J*L) mask) w1 w0 rightCount) J : ℤ) ∧
        KeptBut μ ν bitBase dst 2) := by
  have hspaceBits : work+(J*L+1) ≤ lim.space :=
    (Nat.add_le_add_left (le_max_left _ _) work).trans hspace
  have hspaceTrim : LightSourceRowFlag.space work L U ≤ lim.space := by
    have hh := (Nat.add_le_add_left (le_max_right (J*L+1) (3+(Nat.log 2 (L*U+1)+2))) work).trans hspace
    simpa only [LightSourceRowFlag.space,Nat.add_assoc] using hh
  have hwordBits : ((2^(J*L+1) : ℕ) : ℤ) ≤ lim.word := by
    have hh : 2^(J*L+1) ≤ word J L p U V cap := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hwordTrim : (LightSourceRowFlag.word L p U V cap : ℤ) ≤ lim.word := by
    have hh : LightSourceRowFlag.word L p U V cap ≤ word J L p U V cap := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hwidth : (J : ℤ)*(L : ℤ) ≤ lim.word := by
    exact (by exact_mod_cast (show J*L ≤ lim.space by omega) :
      (J : ℤ)*(L : ℤ) ≤ lim.space).trans hw
  apply Meets.of_body S.main
  unfold body time
  have hb := LightMaskBits.meets (d := d+1) (μ := μ) (L := J*L) (m := mask)
    (dst := bitBase) (work := work) S.bits S.powers S.erase hw (by omega) hspaceBits
    (by omega) hwordBits hmask
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hb _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hb ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskBits.time, LightMaskErase.time, LightSourceTrim.time, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskBits.time, LightMaskErase.time, LightSourceTrim.time, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskBits.time, LightMaskErase.time, LightSourceTrim.time, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> omega)
      on_goal -1 => (rintro r ν₁ ⟨bitsRead,_,kept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hkeep : Kept μ ν₁ bitBase := by
    intro a ha
    exact kept₁ a ⟨by omega,Or.inl ha⟩
  have hoccRead₁ : ∀ j < J, ν₁ (occ+j) = (sel j : ℤ) := by
    intro j hj
    exact (hkeep _ (by omega)).trans (hoccRead j hj)
  have hcandRead₁ : ∀ s < M, ν₁ (candidates+s) = (candidate s : ℤ) := by
    intro s hs
    exact (hkeep _ (by omega)).trans (hcandidateRead s hs)
  have hread0₁ : ∀ s < M, ∀ a < L, ν₁ (maps+2*L*s+a) = (w0 s a : ℤ) := by
    intro s hs a ha
    have he := Nat.mul_le_mul_left (2*L) (show s+1 ≤ M by omega)
    exact (hkeep _ (by nlinarith)).trans (hread0 s hs a ha)
  have hread1₁ : ∀ s < M, ∀ a < L, ν₁ (maps+2*L*s+L+a) = (w1 s a : ℤ) := by
    intro s hs a ha
    have he := Nat.mul_le_mul_left (2*L) (show s+1 ≤ M by omega)
    exact (hkeep _ (by nlinarith)).trans (hread1 s hs a ha)
  have hcountL₁ : ∀ k < K, ∀ r < p, ν₁ (histL+k*p+r) = (leftCount k r : ℤ) := by
    intro k hk r hr
    have he := Nat.mul_le_mul_right p (show k+1 ≤ K by omega)
    exact (hkeep _ (by nlinarith)).trans (hcountL k hk r hr)
  have hcountR₁ : ∀ k < K, ∀ r < p, ν₁ (histR+k*p+r) = (rightCount k r : ℤ) := by
    intro k hk r hr
    have he := Nat.mul_le_mul_right p (show k+1 ≤ K by omega)
    exact (hkeep _ (by nlinarith)).trans (hcountR k hk r hr)
  have ht := S.trim.meets (d := d+1) (μ := ν₁) (J := J) (L := L) (h := h)
    (p := p) (cap := cap) (occ := occ) (maps := maps) (candidates := candidates)
    (histL := histL) (histR := histR) (bitBase := bitBase) (rowOut := rowOut)
    (work := work) (dst := dst) (U := U) (V := V) (M := M) (K := K)
    sel candidate (LightMaskBits.bit (J*L) mask) w0 w1 leftCount rightCount
    hw (by omega) hp hh (by omega) (by omega) (by omega) (by omega) (by omega)
    hbits hrowOut (by omega) hspaceTrim hwordTrim hsel hcandidate hoccRead₁ hcandRead₁
    bitsRead (fun i _ => LightMaskBits.bit_le _ _ i) hread0₁ hread1₁ hbound0 hbound1
    hcountL₁ hcountR₁ hcountBoundL hcountBoundR
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (ht _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen ht ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightMaskBits.time, LightMaskErase.time, LightSourceTrim.time, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightMaskBits.time, LightMaskErase.time, LightSourceTrim.time, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightMaskBits.time, LightMaskErase.time, LightSourceTrim.time, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> omega)
      on_goal -1 => (rintro r ν₂ ⟨left,right,kept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨left,right,?_⟩
  intro a ⟨ha,hout⟩
  exact (kept₂ a ⟨by omega,hout⟩).trans (hkeep a ha)

def program : Program :=
  [body 1 4,LightMaskBits.body 2 3,powTableBody,LightMaskErase.body 3,
    LightSourceTrim.body 5,LightSourceRowFlag.body 6 7 8,LightSourceRowScan.body,
    emodBody,LightSourceFlagTest.body]

def programProcs : Procs program 0 :=
  ⟨1,2,3,4,rfl,rfl,rfl,⟨5,6,7,8,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

theorem time_bound (J L U : ℕ) :
    time J L U ≤ 300*(J*L+1)^2+
      J*(150*L+464*(Nat.log 2 (L*U+1)+1)+250)+200 := by
  have hb := LightMaskBits.time_bound (J*L)
  have ht := LightSourceTrim.time_bound J L U
  unfold time
  omega

end ThreeSum.LightSourceMaskFlags
end

section
/-! unit: Submission.ThreeSum.LightSourceFlagArray (from Submission/Submission/ThreeSum/LightSourceFlagArray.lean) -/

/-!
# Constructing contiguous arrays of independent source flags

The actual loop reads the already enumerated global masks. For each one it
constructs both independent flags from selected maps and retained bucket
counts, then writes the two orientations in separate adjacent arrays. Powers,
Boolean coordinates and local arithmetic scratch are reused across masks.
-/

namespace ThreeSum.LightSourceFlagArray

open Light SourceFlagProduct

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def flag (J L h p cap : ℕ) (sel candidate : ℕ → ℕ)
    (w0 w1 counts : ℕ → ℕ → ℕ) (mask : ℕ) : ℕ :=
  product (LightSourceTrim.rowFlag L h p cap sel candidate
    (LightMaskBits.bit (J*L) mask) w0 w1 counts) J

theorem flag_le (J L h p cap : ℕ) (sel candidate : ℕ → ℕ)
    (w0 w1 counts : ℕ → ℕ → ℕ) (mask : ℕ) :
    flag J L h p cap sel candidate w0 w1 counts mask ≤ 1 :=
  product_le _ (fun _ _ => LightSourceTrim.rowFlag_le ..) le_rfl

/-- Arguments: the same map/table inputs as the single-mask program, followed
by mask array, mask count, paired-array output, and three scratch pointers. -/
def body (pFlag : ℕ) : Stmt :=
  .for 16 (v 11) (
    (Stmt.seq (
    .call pFlag [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,
      M ((Expr.op Op.add (v 10 ) ( v 16))),(Expr.op Op.add (v 12 ) ( (Expr.op Op.mul (k 2 ) ( v 11)))),v 13,v 14,v 15] 17 ) (Stmt.seq (
    .store ((Expr.op Op.add (v 12 ) ( v 16))) (M ((Expr.op Op.add (v 12 ) ( (Expr.op Op.mul (k 2 ) ( v 11)))))) ) (
    .store ((Expr.op Op.add (Expr.op Op.add (v 12 ) ( v 11 )) ( v 16))) (M ((Expr.op Op.add (Expr.op Op.add (v 12 ) ( (Expr.op Op.mul (k 2 ) ( v 11)) )) ( k 1))))))))

def time (n J L U : ℕ) : ℕ := n*(LightSourceMaskFlags.time J L U+200)+10

structure Procs (P : Program) (pMain : ℕ) where
  pFlag : ℕ
  flagProcs : LightSourceMaskFlags.Procs P pFlag
  main : P[pMain]? = some (body pFlag)

def Inv (μ : ℕ → ℤ) (J L h p cap occ maps candidates histL histR masks n dst bitBase rowOut work : ℕ)
    (sel candidate mask : ℕ → ℕ) (w0 w1 leftCount rightCount : ℕ → ℕ → ℕ)
    (i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (ν : ℕ → ℤ),
    σ = ⟨frame [J,L,h,p,cap,occ,maps,candidates,histL,histR,masks,n,dst,bitBase,rowOut,work,i,r],ν⟩ ∧
    (∀ j < i, ν (dst+j) = (flag J L h p cap sel candidate w0 w1 leftCount (mask j) : ℤ)) ∧
    (∀ j < i, ν (dst+n+j) = (flag J L h p cap sel candidate w1 w0 rightCount (mask j) : ℤ)) ∧
    KeptBut μ ν bitBase dst (2*n+2)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (S : Procs P pMain)
    {μ : ℕ → ℤ} {J L h p cap occ maps candidates histL histR masks n dst bitBase rowOut work U V M K : ℕ}
    (sel candidate mask : ℕ → ℕ) (w0 w1 leftCount rightCount : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*L+4 ≤ lim.depth)
    (hp : 0 < p) (hh : h ≤ L)
    (hocc : occ+J ≤ dst) (hmaps : maps+2*L*M ≤ dst)
    (hcandidates : candidates+M ≤ dst)
    (hleft : histL+K*p ≤ dst) (hright : histR+K*p ≤ dst)
    (hmasks : masks+n ≤ dst) (hdst : dst+2*n+2 ≤ bitBase)
    (hbits : bitBase+J*L ≤ rowOut) (hrowOut : rowOut+2 ≤ work)
    (hspace : LightSourceMaskFlags.space work J L U ≤ lim.space)
    (hword : (LightSourceMaskFlags.word J L p U V cap : ℤ) ≤ lim.word)
    (hsel : ∀ j < J, sel j < M) (hcandidate : ∀ s < M, candidate s < K)
    (hoccRead : ∀ j < J, μ (occ+j) = (sel j : ℤ))
    (hcandidateRead : ∀ s < M, μ (candidates+s) = (candidate s : ℤ))
    (hread0 : ∀ s < M, ∀ a < L, μ (maps+2*L*s+a) = (w0 s a : ℤ))
    (hread1 : ∀ s < M, ∀ a < L, μ (maps+2*L*s+L+a) = (w1 s a : ℤ))
    (hbound0 : ∀ s < M, ∀ a < L, w0 s a ≤ U)
    (hbound1 : ∀ s < M, ∀ a < L, w1 s a ≤ U)
    (hcountL : ∀ k < K, ∀ r < p, μ (histL+k*p+r) = (leftCount k r : ℤ))
    (hcountR : ∀ k < K, ∀ r < p, μ (histR+k*p+r) = (rightCount k r : ℤ))
    (hcountBoundL : ∀ k < K, ∀ r < p, leftCount k r ≤ V)
    (hcountBoundR : ∀ k < K, ∀ r < p, rightCount k r ≤ V)
    (hmaskRead : ∀ i < n, μ (masks+i) = (mask i : ℤ))
    (hmaskBound : ∀ i < n, mask i < 2^(J*L)) :
    Meets lim P pMain d
      [J,L,h,p,cap,occ,maps,candidates,histL,histR,masks,n,dst,bitBase,rowOut,work]
      μ (time n J L U) (fun _ ν =>
        (∀ i < n, ν (dst+i) = (flag J L h p cap sel candidate w0 w1 leftCount (mask i) : ℤ)) ∧
        (∀ i < n, ν (dst+n+i) = (flag J L h p cap sel candidate w1 w0 rightCount (mask i) : ℤ)) ∧
        KeptBut μ ν bitBase dst (2*n+2)) := by
  have hspace' : work ≤ lim.space := by
    unfold LightSourceMaskFlags.space at hspace
    omega
  have hone : (1 : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (show 1 ≤ lim.space by omega)).trans hw
  apply Meets.of_body S.main
  unfold body time
  refine Ends.for (Inv μ J L h p cap occ maps candidates histL histR masks n dst bitBase rowOut work
    sel candidate mask w0 w1 leftCount rightCount) n
    (LightSourceMaskFlags.time J L U+192) ?start ?round ?done ?bound
  case start =>
    refine ⟨0,μ,?_,?_,?_,fun _ _ => rfl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro j hj; omega
    · intro j hj; omega
  case round =>
    rintro i _ hi _ ⟨r,ν,rfl,leftWritten,rightWritten,kept⟩
    have hkeep : Kept μ ν dst := by
      intro a ha
      exact kept a ⟨by omega,Or.inl ha⟩
    have hocc' : ∀ j < J, ν (occ+j) = (sel j : ℤ) := by
      intro j hj
      exact (hkeep _ (by omega)).trans (hoccRead j hj)
    have hcan' : ∀ s < M, ν (candidates+s) = (candidate s : ℤ) := by
      intro s hs
      exact (hkeep _ (by omega)).trans (hcandidateRead s hs)
    have hread0' : ∀ s < M, ∀ a < L, ν (maps+2*L*s+a) = (w0 s a : ℤ) := by
      intro s hs a ha
      have he := Nat.mul_le_mul_left (2*L) (show s+1 ≤ M by omega)
      exact (hkeep _ (by nlinarith)).trans (hread0 s hs a ha)
    have hread1' : ∀ s < M, ∀ a < L, ν (maps+2*L*s+L+a) = (w1 s a : ℤ) := by
      intro s hs a ha
      have he := Nat.mul_le_mul_left (2*L) (show s+1 ≤ M by omega)
      exact (hkeep _ (by nlinarith)).trans (hread1 s hs a ha)
    have hcountL' : ∀ k < K, ∀ r < p, ν (histL+k*p+r) = (leftCount k r : ℤ) := by
      intro k hk r hr
      have he := Nat.mul_le_mul_right p (show k+1 ≤ K by omega)
      exact (hkeep _ (by nlinarith)).trans (hcountL k hk r hr)
    have hcountR' : ∀ k < K, ∀ r < p, ν (histR+k*p+r) = (rightCount k r : ℤ) := by
      intro k hk r hr
      have he := Nat.mul_le_mul_right p (show k+1 ≤ K by omega)
      exact (hkeep _ (by nlinarith)).trans (hcountR k hk r hr)
    have hmask : ν (masks+i) = (mask i : ℤ) :=
      (hkeep _ (by omega)).trans (hmaskRead i hi)
    have hrun := S.flagProcs.meets (d := d+1) (μ := ν)
      (J := J) (L := L) (h := h) (p := p) (cap := cap) (occ := occ) (maps := maps)
      (candidates := candidates) (histL := histL) (histR := histR) (mask := mask i)
      (dst := dst+2*n) (bitBase := bitBase) (rowOut := rowOut) (work := work)
      (U := U) (V := V) (M := M) (K := K)
      sel candidate w0 w1 leftCount rightCount hw (by omega) hp hh
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hbits hrowOut hspace hword
      (hmaskBound i hi) hsel hcandidate hocc' hcan' hread0' hread1' hbound0 hbound1
      hcountL' hcountR' hcountBoundL hcountBoundR
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hrun _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hrun ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hmask, LightSourceMaskFlags.time, LightMaskBits.time, LightMaskErase.time, LightSourceTrim.time, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hmask, LightSourceMaskFlags.time, LightMaskBits.time, LightMaskErase.time, LightSourceTrim.time, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hmask, LightSourceMaskFlags.time, LightMaskBits.time, LightMaskErase.time, LightSourceTrim.time, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> omega)
      on_goal -1 => (rintro q ν₁ ⟨left,right,kept₁⟩; try with_unfolding_none refine Ends.skip ?_))
    have hl : ν₁ (dst+2*n) = (flag J L h p cap sel candidate w0 w1 leftCount (mask i) : ℤ) := left
    have hr : ν₁ (dst+2*n+1) = (flag J L h p cap sel candidate w1 w0 rightCount (mask i) : ℤ) := right
    have hlB := flag_le J L h p cap sel candidate w0 w1 leftCount (mask i)
    have hrB := flag_le J L h p cap sel candidate w1 w0 rightCount (mask i)
    have haddr : ((dst : ℤ)+2*(n : ℤ)).toNat = dst+2*n := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using Int.toNat_natCast (dst+2*n)
    have haddrR : ((dst : ℤ)+2*(n : ℤ)+1).toNat = dst+2*n+1 := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using Int.toNat_natCast (dst+2*n+1)
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+i) (flag J L h p cap sel candidate w0 w1 leftCount (mask i) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hl, haddr, LightSourceMaskFlags.time, LightMaskBits.time, LightMaskErase.time, LightSourceTrim.time, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hl, haddr, LightSourceMaskFlags.time, LightMaskBits.time, LightMaskErase.time, LightSourceTrim.time, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hl, haddr, LightSourceMaskFlags.time, LightMaskBits.time, LightMaskErase.time, LightSourceTrim.time, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    have hr' : Function.update ν₁ (dst+i)
        (flag J L h p cap sel candidate w0 w1 leftCount (mask i) : ℤ) (dst+2*n+1) =
        (flag J L h p cap sel candidate w1 w0 rightCount (mask i) : ℤ) := by
      rw [Function.update_of_ne (by omega)]
      exact hr
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+n+i) (flag J L h p cap sel candidate w1 w0 rightCount (mask i) : ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr', haddrR, LightSourceMaskFlags.time, LightMaskBits.time, LightMaskErase.time, LightSourceTrim.time, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hr', haddrR, LightSourceMaskFlags.time, LightMaskBits.time, LightMaskErase.time, LightSourceTrim.time, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr', haddrR, LightSourceMaskFlags.time, LightMaskBits.time, LightMaskErase.time, LightSourceTrim.time, LightSourceRowFlag.time, LightSourceRowScan.time, LightResidues.residueBudget, LightSourceFlagTest.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,q,Function.update
      (Function.update ν₁ (dst+i) (flag J L h p cap sel candidate w0 w1 leftCount (mask i) : ℤ))
      (dst+n+i) (flag J L h p cap sel candidate w1 w0 rightCount (mask i) : ℤ),
      by simp [update_frame_setLocal],?_,?_,?_⟩
    · intro j hj
      rw [Function.update_of_ne (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Function.update_of_ne (by omega)]
        exact (kept₁ _ ⟨by omega,Or.inl (by omega)⟩).trans (leftWritten j hj)
      · simp
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
        exact (kept₁ _ ⟨by omega,Or.inl (by omega)⟩).trans (rightWritten j hj)
      · simp
    · intro a ⟨ha,hout⟩
      rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
      exact (kept₁ a ⟨ha,by omega⟩).trans (kept a ⟨ha,hout⟩)
  case done =>
    rintro _ _ ⟨r,ν,rfl,left,right,kept⟩
    exact ⟨left,right,kept⟩
  case bound =>
    rintro i _ _ _ ⟨r,ν,rfl,_,_,_⟩
    simp

def program : Program :=
  [body 1,LightSourceMaskFlags.body 2 5,LightMaskBits.body 3 4,powTableBody,LightMaskErase.body 4,
    LightSourceTrim.body 6,LightSourceRowFlag.body 7 8 9,LightSourceRowScan.body,
    emodBody,LightSourceFlagTest.body]

def programProcs : Procs program 0 :=
  ⟨1,⟨2,3,4,5,rfl,rfl,rfl,⟨6,7,8,9,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩

theorem time_bound (n J L U : ℕ) :
    time n J L U ≤ n*(300*(J*L+1)^2+
      J*(150*L+464*(Nat.log 2 (L*U+1)+1)+250)+400)+10 := by
  have hh := LightSourceMaskFlags.time_bound J L U
  unfold time
  exact Nat.add_le_add_right (Nat.mul_le_mul_left n (by omega)) 10

end ThreeSum.LightSourceFlagArray
end

section
/-! unit: Submission.ThreeSum.LightSourcePreparation (from Submission/Submission/ThreeSum/LightSourcePreparation.lean) -/

/-!
# Actual endpoint and independent-flag preparation from stored selected maps

The host constructs radix coefficient rows, both raw endpoint arrays, and
both independent trim-flag arrays. All four arrays are retained for the
original-input histogram/source-stage constructors.
-/

namespace ThreeSum.LightSourcePreparation

open Light BlockCoefficientRows

set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

/-- Arguments: J, L, required row size, local prime, cap; occurrence/maps/
candidate/table pointers; mask array/count; coefficient rows, raw arrays,
paired flag arrays, and reusable scratch. -/
def body (pHashes pFlags : ℕ) : Stmt :=
  (Stmt.seq (
  .call pHashes [v 0,v 1,v 3,v 5,v 6,v 12,v 13,v 10,v 14,v 15,v 11,v 19] 20 ) (
  .call pFlags [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 16,v 17,v 18,v 19] 20
))

def time (n J L U : ℕ) : ℕ :=
  LightBlockSourceHashes.time J L n+LightSourceFlagArray.time n J L U+200

def word (J L p U V cap : ℕ) : ℕ :=
  LightBlockSourceHashes.word J L p U+LightSourceMaskFlags.word J L p U V cap

def space (work J L U : ℕ) : ℕ :=
  max (LightBlockSourceHashes.space work J L) (LightSourceMaskFlags.space work J L U)

structure Procs (P : Program) (pMain : ℕ) where
  pHashes : ℕ
  pFlags : ℕ
  hashes : LightBlockSourceHashes.Procs P pHashes
  flags : LightSourceFlagArray.Procs P pFlags
  main : P[pMain]? = some (body pHashes pFlags)

variable {lim : Limits} {P : Program} {d : ℕ}

theorem Procs.meets {pMain : ℕ} (C : Procs P pMain)
    {μ : ℕ → ℤ} {J L h p cap occ maps candidates histL histR masks n coeff0 coeff1 rawLeft rawRight flags
      bitBase rowOut work U V M K : ℕ}
    (sel candidate mask : ℕ → ℕ) (w0 w1 leftCount rightCount : ℕ → ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+J*L+5 ≤ lim.depth)
    (hp : 0 < p) (hh : h ≤ L)
    (hocc : occ+J ≤ coeff0) (hmaps : maps+2*L*M ≤ coeff0)
    (hcandidates : candidates+M ≤ coeff0)
    (hleft : histL+K*p ≤ coeff0) (hright : histR+K*p ≤ coeff0)
    (hmasks : masks+n ≤ coeff0) (hc0 : coeff0+J*L ≤ coeff1)
    (hc1 : coeff1+J*L ≤ rawLeft) (hrawLeft : rawLeft+n ≤ rawRight)
    (hrawRight : rawRight+n ≤ flags) (hflags : flags+2*n+2 ≤ bitBase)
    (hbits : bitBase+J*L ≤ rowOut) (hrowOut : rowOut+2 ≤ work)
    (hspace : space work J L U ≤ lim.space)
    (hword : (word J L p U V cap : ℤ) ≤ lim.word)
    (hsel : ∀ j < J, sel j < M) (hcandidate : ∀ s < M, candidate s < K)
    (hoccRead : ∀ j < J, μ (occ+j) = (sel j : ℤ))
    (hcandidateRead : ∀ s < M, μ (candidates+s) = (candidate s : ℤ))
    (hread0 : ∀ s < M, ∀ a < L, μ (maps+2*L*s+a) = (w0 s a : ℤ))
    (hread1 : ∀ s < M, ∀ a < L, μ (maps+2*L*s+L+a) = (w1 s a : ℤ))
    (hbound0 : ∀ s < M, ∀ a < L, w0 s a ≤ U)
    (hbound1 : ∀ s < M, ∀ a < L, w1 s a ≤ U)
    (hcountL : ∀ k < K, ∀ r < p, μ (histL+k*p+r) = (leftCount k r : ℤ))
    (hcountR : ∀ k < K, ∀ r < p, μ (histR+k*p+r) = (rightCount k r : ℤ))
    (hcountBoundL : ∀ k < K, ∀ r < p, leftCount k r ≤ V)
    (hcountBoundR : ∀ k < K, ∀ r < p, rightCount k r ≤ V)
    (hmaskRead : ∀ i < n, μ (masks+i) = (mask i : ℤ))
    (hmaskBound : ∀ i < n, mask i < 2^(J*L)) :
    Meets lim P pMain d
      [J,L,h,p,cap,occ,maps,candidates,histL,histR,masks,n,coeff0,coeff1,rawLeft,rawRight,
        flags,bitBase,rowOut,work]
      μ (time n J L U) (fun _ ν =>
        (∀ i < n, ν (rawLeft+i) =
          (OneHotMask.eval (flat J L p sel w0) (flat J L p sel w1) (J*L) (mask i) : ℤ)) ∧
        (∀ i < n, ν (rawRight+i) =
          (OneHotMask.eval (flat J L p sel w1) (flat J L p sel w0) (J*L) (mask i) : ℤ)) ∧
        (∀ i < n, ν (flags+i) =
          (LightSourceFlagArray.flag J L h p cap sel candidate w0 w1 leftCount (mask i) : ℤ)) ∧
        (∀ i < n, ν (flags+n+i) =
          (LightSourceFlagArray.flag J L h p cap sel candidate w1 w0 rightCount (mask i) : ℤ)) ∧
        Kept μ ν coeff0) := by
  have hsHash : LightBlockSourceHashes.space work J L ≤ lim.space :=
    (le_max_left _ _).trans hspace
  have hsFlag : LightSourceMaskFlags.space work J L U ≤ lim.space :=
    (le_max_right _ _).trans hspace
  have hwHash : (LightBlockSourceHashes.word J L p U : ℤ) ≤ lim.word := by
    have hh : LightBlockSourceHashes.word J L p U ≤ word J L p U V cap := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  have hwFlag : (LightSourceMaskFlags.word J L p U V cap : ℤ) ≤ lim.word := by
    have hh : LightSourceMaskFlags.word J L p U V cap ≤ word J L p U V cap := by unfold word; omega
    exact (Int.ofNat_le.mpr hh).trans hword
  apply Meets.of_body C.main
  unfold body time
  have hhash := C.hashes.meets (d := d+1) (μ := μ) (J := J) (L := L) (p := p)
    (occ := occ) (maps := maps) (coeff0 := coeff0) (coeff1 := coeff1) (masks := masks)
    (rawLeft := rawLeft) (rawRight := rawRight) (n := n) (work := work) (U := U) (M := M)
    sel mask w0 w1 hw hp (by omega) hsHash hocc hmaps hmasks hc0 hc1 hrawLeft (by omega)
    hwHash hsel hoccRead hread0 hread1 hbound0 hbound1 hmaskRead hmaskBound
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hhash _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hhash ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockSourceHashes.time, LightBlockCoefficients.time, LightBlockCoefficients.roundTime, LightMaskHashes.time, LightOneHot.time, LightScaleArray.time, LightSourceFlagArray.time, LightSourceMaskFlags.time, LightMaskBits.time, LightSourceTrim.time, LightSourceRowFlag.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBlockSourceHashes.time, LightBlockCoefficients.time, LightBlockCoefficients.roundTime, LightMaskHashes.time, LightOneHot.time, LightScaleArray.time, LightSourceFlagArray.time, LightSourceMaskFlags.time, LightMaskBits.time, LightSourceTrim.time, LightSourceRowFlag.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBlockSourceHashes.time, LightBlockCoefficients.time, LightBlockCoefficients.roundTime, LightMaskHashes.time, LightOneHot.time, LightScaleArray.time, LightSourceFlagArray.time, LightSourceMaskFlags.time, LightMaskBits.time, LightSourceTrim.time, LightSourceRowFlag.time] <;> omega)
      on_goal -1 => (rintro r ν₁ ⟨rawL,rawR,rows,kept₁⟩; try with_unfolding_none refine Ends.skip ?_))
  have hocc' : ∀ j < J, ν₁ (occ+j) = (sel j : ℤ) := by
    intro j hj
    exact (kept₁ _ (by omega)).trans (hoccRead j hj)
  have hcan' : ∀ s < M, ν₁ (candidates+s) = (candidate s : ℤ) := by
    intro s hs
    exact (kept₁ _ (by omega)).trans (hcandidateRead s hs)
  have hread0' : ∀ s < M, ∀ a < L, ν₁ (maps+2*L*s+a) = (w0 s a : ℤ) := by
    intro s hs a ha
    have he := Nat.mul_le_mul_left (2*L) (show s+1 ≤ M by omega)
    exact (kept₁ _ (by nlinarith)).trans (hread0 s hs a ha)
  have hread1' : ∀ s < M, ∀ a < L, ν₁ (maps+2*L*s+L+a) = (w1 s a : ℤ) := by
    intro s hs a ha
    have he := Nat.mul_le_mul_left (2*L) (show s+1 ≤ M by omega)
    exact (kept₁ _ (by nlinarith)).trans (hread1 s hs a ha)
  have hcountL' : ∀ k < K, ∀ r < p, ν₁ (histL+k*p+r) = (leftCount k r : ℤ) := by
    intro k hk r hr
    have he := Nat.mul_le_mul_right p (show k+1 ≤ K by omega)
    exact (kept₁ _ (by nlinarith)).trans (hcountL k hk r hr)
  have hcountR' : ∀ k < K, ∀ r < p, ν₁ (histR+k*p+r) = (rightCount k r : ℤ) := by
    intro k hk r hr
    have he := Nat.mul_le_mul_right p (show k+1 ≤ K by omega)
    exact (kept₁ _ (by nlinarith)).trans (hcountR k hk r hr)
  have hmask' : ∀ i < n, ν₁ (masks+i) = (mask i : ℤ) := by
    intro i hi
    exact (kept₁ _ (by omega)).trans (hmaskRead i hi)
  have hf := C.flags.meets (d := d+1) (μ := ν₁) (J := J) (L := L) (h := h) (p := p)
    (cap := cap) (occ := occ) (maps := maps) (candidates := candidates)
    (histL := histL) (histR := histR) (masks := masks) (n := n) (dst := flags)
    (bitBase := bitBase) (rowOut := rowOut) (work := work) (U := U) (V := V) (M := M) (K := K)
    sel candidate mask w0 w1 leftCount rightCount hw (by omega) hp hh
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hflags hbits hrowOut hsFlag hwFlag hsel hcandidate hocc' hcan' hread0' hread1'
    hbound0 hbound1 hcountL' hcountR' hcountBoundL hcountBoundR hmask' hmaskBound
  (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hf _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hf ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, LightBlockSourceHashes.time, LightBlockCoefficients.time, LightBlockCoefficients.roundTime, LightMaskHashes.time, LightOneHot.time, LightScaleArray.time, LightSourceFlagArray.time, LightSourceMaskFlags.time, LightMaskBits.time, LightSourceTrim.time, LightSourceRowFlag.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [LightBlockSourceHashes.time, LightBlockCoefficients.time, LightBlockCoefficients.roundTime, LightMaskHashes.time, LightOneHot.time, LightScaleArray.time, LightSourceFlagArray.time, LightSourceMaskFlags.time, LightMaskBits.time, LightSourceTrim.time, LightSourceRowFlag.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, LightBlockSourceHashes.time, LightBlockCoefficients.time, LightBlockCoefficients.roundTime, LightMaskHashes.time, LightOneHot.time, LightScaleArray.time, LightSourceFlagArray.time, LightSourceMaskFlags.time, LightMaskBits.time, LightSourceTrim.time, LightSourceRowFlag.time] <;> omega)
      on_goal -1 => (rintro r ν₂ ⟨leftFlags,rightFlags,kept₂⟩; try with_unfolding_none refine Ends.skip ?_))
  refine ⟨?_,?_,leftFlags,rightFlags,?_⟩
  · intro i hi
    exact (kept₂ _ ⟨by omega,Or.inl (by omega)⟩).trans (rawL i hi)
  · intro i hi
    exact (kept₂ _ ⟨by omega,Or.inl (by omega)⟩).trans (rawR i hi)
  · intro a ha
    exact (kept₂ a ⟨by omega,Or.inl (by omega)⟩).trans (kept₁ a ha)

def program : Program :=
  [body 1 7,LightBlockSourceHashes.body 2 5,LightBlockCoefficients.body 3 4,
    powTableBody,LightScaleArray.body,LightMaskHashes.body 3 6,LightOneHot.body 6,
    LightSourceFlagArray.body 8,LightSourceMaskFlags.body 9 12,
    LightMaskBits.body 10 11,powTableBody,LightMaskErase.body 11,
    LightSourceTrim.body 13,LightSourceRowFlag.body 14 15 16,LightSourceRowScan.body,
    emodBody,LightSourceFlagTest.body]

def programProcs : Procs program 0 :=
  ⟨1,7,⟨2,3,4,5,6,rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨8,⟨9,10,11,12,rfl,rfl,rfl,⟨13,14,15,16,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩

theorem time_bound (n J L U : ℕ) :
    time n J L U ≤ 300*(J+1)*(L+1)+600*(J*L+1)*(n+1)+
      n*(300*(J*L+1)^2+J*(150*L+464*(Nat.log 2 (L*U+1)+1)+250)+400)+410 := by
  have hh := LightBlockSourceHashes.time_bound J L n
  have hf := LightSourceFlagArray.time_bound n J L U
  unfold time
  omega

end ThreeSum.LightSourcePreparation
end

section
/-! unit: Submission.ThreeSum.BlockSourceRows (from Submission/Submission/ThreeSum/BlockSourceRows.lean) -/

/-!
# Global mask bits are the exact local block rows

The physical row scan's cardinality and two raw hashes agree with the local
subsets and one-hot words in `BlockEncoding`. This bridge allows independent
trimming to use the selected map's exact retained bucket-count table.
-/

namespace ThreeSum.BlockSourceRows

open Finset BlockRows BlockIndex LightSourceRowScan
open LocalHashMoments
open scoped BigOperators

set_option maxHeartbeats 1000000

def bits {J L : ℕ} (S : Finset (Coord J L)) (j : Fin J) (i : ℕ) : ℕ :=
  LightMaskBits.bit (J*L) (SubsetAddress.subsetMask (indexSet S)) (j.val*L+i)

theorem bits_fin {J L : ℕ} (S : Finset (Coord J L)) (j : Fin J) (i : Fin L) :
    bits S j i.val = if i ∈ row S j then 1 else 0 := by
  have hh := LightMaskBits.bit_subsetMask (indexSet S) (coordEquiv J L ⟨j,i⟩)
  simpa only [bits,coordEquiv_val,mem_indexSet,mem_row] using hh

theorem count_eq_card {J L : ℕ} (S : Finset (Coord J L)) (j : Fin J) :
    count (bits S j) L = (row S j).card := by
  rw [count,← Fin.sum_univ_eq_sum_range]
  have he : row S j = (univ : Finset (Fin L)).filter (fun i => i ∈ row S j) := by
    ext i
    simp
  conv_rhs => rw [he,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  exact bits_fin S j i

theorem hash_eq_eval {L : ℕ} (s : Finset (Fin L)) (b : ℕ → ℕ)
    (w0 w1 : Fin L → ℕ) (hb : ∀ i : Fin L, b i.val = if i ∈ s then 1 else 0) :
    hash b (OneHotMask.extend w0) (OneHotMask.extend w1) L =
      OneHotMask.eval (OneHotMask.extend w0) (OneHotMask.extend w1)
        L (SubsetAddress.subsetMask s) := by
  unfold LightSourceRowScan.hash
  rw [← Fin.sum_univ_eq_sum_range,OneHotMask.eval_subsetMask]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hb i,OneHotMask.extend_fin,OneHotMask.extend_fin]
  by_cases hmem : i ∈ s <;> simp [hmem]

theorem left_hash {h J : ℕ} (S : Finset (Coord J (512*h))) (j : Fin J)
    (w : Weight (512*h) (LocalField h)) :
    (hash (bits S j) (OneHotMask.extend fun i => (w (i,false)).val)
      (OneHotMask.extend fun i => (w (i,true)).val) (512*h) : ℤ) =
      GlobalEncoding.rawHash w (LocalGraph.leftWord (row S j)) := by
  rw [hash_eq_eval (row S j) (bits S j) _ _ (bits_fin S j),OneHotMask.eval_rawLeft]

theorem right_hash {h J : ℕ} (S : Finset (Coord J (512*h))) (j : Fin J)
    (w : Weight (512*h) (LocalField h)) :
    (hash (bits S j) (OneHotMask.extend fun i => (w (i,true)).val)
      (OneHotMask.extend fun i => (w (i,false)).val) (512*h) : ℤ) =
      GlobalEncoding.rawHash w (LocalGraph.rightWord (row S j)) := by
  rw [hash_eq_eval (row S j) (bits S j) _ _ (bits_fin S j),OneHotMask.eval_rawRight]

end ThreeSum.BlockSourceRows
end

section
/-! unit: Submission.ThreeSum.IndexedGreedy (from Submission/Submission/ThreeSum/IndexedGreedy.lean) -/

/-!
# Linking array extrema to the finite greedy-cover definition

The program scans indices in increasing order and retains the first
maximum. This is exactly the tie rule in `List.argmax` used by the
mathematical cover construction.
-/

namespace ThreeSum.IndexedGreedy

open LightMinimum

theorem argmax_range (f : ℕ → ℕ) {n : ℕ} (hn : 0 < n) :
    (List.range n).argmax f = some (least (fun i => -(f i : ℤ)) n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [least]
    | succ n =>
      rw [List.range_succ,List.argmax_concat,ih (by omega)]
      change (if f (least (fun i => -(f i : ℤ)) (n+1)) < f (n+1)
        then some (n+1) else some (least (fun i => -(f i : ℤ)) (n+1))) =
        some (if -(f (n+1) : ℤ) < -(f (least (fun i => -(f i : ℤ)) (n+1)) : ℤ)
          then n+1 else least (fun i => -(f i : ℤ)) (n+1))
      split_ifs <;> first | rfl | omega

theorem argmax_map {α β : Type*} (g : α → β) (f : β → ℕ) (xs : List α) :
    (xs.map g).argmax f = (xs.argmax (f ∘ g)).map g := by
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [List.map_append,List.map_singleton,List.argmax_concat,ih,List.argmax_concat]
    cases h : xs.argmax (f ∘ g) with
    | none => rfl
    | some y =>
      simp only [Option.map_some,Function.comp_apply]
      split <;> rfl

theorem selectMap_indices {U : Type*} [DecidableEq U]
    (covers : ℕ → U → Prop) [DecidableRel covers]
    (targets : Finset U) {n : ℕ} (hn : 0 < n) :
    Cover.selectMap (List.range n) covers targets =
      least (fun i => -((targets.filter (covers i)).card : ℤ)) n := by
  unfold Cover.selectMap
  rw [argmax_range _ hn]
  rfl

theorem selectMap_mapped {α : Type*} [Inhabited α]
    {U : Type*} [DecidableEq U]
    (g : ℕ → α) (covers : α → U → Prop) [DecidableRel covers]
    (targets : Finset U) {n : ℕ} (hn : 0 < n) :
    Cover.selectMap ((List.range n).map g) covers targets =
      g (least (fun i => -((targets.filter (covers (g i))).card : ℤ)) n) := by
  unfold Cover.selectMap
  rw [argmax_map,argmax_range _ hn]
  rfl

end ThreeSum.IndexedGreedy
end

section
/-! unit: Submission.ThreeSum.LightCoverScores (from Submission/Submission/ThreeSum/LightCoverScores.lean) -/

/-!
# Computing all local-cover candidate scores

The input is a row-major Boolean cover matrix and an active-target vector.
This literal loop calls the checked Boolean scan once per row and stores
the negative count. A subsequent minimum scan selects the first maximum.
-/

namespace ThreeSum.LightCoverScores

open Light

def score (matrix : ℕ → ℕ → ℕ) (active : ℕ → ℕ) (cols row : ℕ) : ℕ :=
  LightBooleanDot.dot (matrix row) active cols

def body (pDot : ℕ) : Stmt :=
  .for 5 (v 4) (
    (Stmt.seq (
    .call pDot [(Expr.op Op.add (v 0 ) ( (Expr.op Op.mul (v 5 ) ( v 3)))),v 1,v 3] 6 ) (
    .store ((Expr.op Op.add (v 2 ) ( v 5))) ((Expr.op Op.sub (k 0 ) ( v 6))))))

def time (rows cols : ℕ) : ℕ := rows*(LightBooleanDot.time cols+70)+6

def Inv (μ : ℕ → ℤ) (matrix : ℕ → ℕ → ℕ) (active : ℕ → ℕ)
    (src activePtr dst rows cols i : ℕ) (σ : State) : Prop :=
  ∃ (v : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [src,activePtr,dst,cols,rows,i,v],μ'⟩ ∧
    (∀ j < i, μ' (dst+j) = -(score matrix active cols j : ℤ)) ∧
    SameOutside μ μ' dst rows

variable {lim : Limits} {P : Program} {d : ℕ}

theorem meets {pMain pDot : ℕ}
    (hmain : P[pMain]? = some (body pDot))
    (hdot : P[pDot]? = some LightBooleanDot.body)
    {μ : ℕ → ℤ} {src activePtr dst rows cols : ℕ}
    (matrix : ℕ → ℕ → ℕ) (active : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hsrc : src+rows*cols ≤ dst) (hactive : activePtr+cols ≤ dst)
    (hspace : dst+rows ≤ lim.space)
    (hread : ∀ i < rows, ∀ j < cols, μ (src+i*cols+j) = (matrix i j : ℤ))
    (hreadActive : ∀ j < cols, μ (activePtr+j) = (active j : ℤ))
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1)
    (hactiveValue : ∀ j < cols, active j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim P pMain d [src,activePtr,dst,cols,rows] μ (time rows cols)
      (fun _ μ' => (∀ i < rows, μ' (dst+i) = -(score matrix active cols i : ℤ)) ∧
        SameOutside μ μ' dst rows) := by
  apply Meets.of_body hmain
  unfold body time
  refine Ends.for (Inv μ matrix active src activePtr dst rows cols)
    rows (LightBooleanDot.time cols+62) ?_ ?_ ?_ ?_
  · refine ⟨0,μ,?_,?_,SameOutside.refl⟩
    · exact congrArg (fun loc => (⟨loc,μ⟩ : State))
        ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm)
    · intro j hj
      omega
  · rintro i _ hi _ ⟨v,μ',rfl,written,kept⟩
    have himul : (i+1)*cols ≤ rows*cols := Nat.mul_le_mul_right cols (by omega)
    have hrow : src+i*cols+cols ≤ dst := by nlinarith
    have hrowRead : ∀ j < cols, μ' (src+i*cols+j) = (matrix i j : ℤ) := by
      intro j hj
      rw [kept _ (by omega)]
      exact hread i hi j hj
    have hactRead : ∀ j < cols, μ' (activePtr+j) = (active j : ℤ) := by
      intro j hj
      rw [kept _ (by omega)]
      exact hreadActive j hj
    have hrowSpace : src+i*cols+cols ≤ lim.space := by omega
    have hactiveSpace : activePtr+cols ≤ lim.space := by omega
    have hmul : ((i*cols : ℕ) : ℤ) ≤ lim.word := by
      have hh : i*cols ≤ lim.space := by omega
      exact (by exact_mod_cast hh : ((i*cols : ℕ) : ℤ) ≤ lim.space).trans hw
    have haddr : ((src : ℤ)+(i : ℤ)*cols).toNat = src+i*cols := by
      rw [← Nat.cast_mul,← Nat.cast_add,Int.toNat_natCast]
    have hcall := LightBooleanDot.meets (d := d+1) (μ := μ')
      (srcA := src+i*cols) (srcB := activePtr) (n := cols)
      hdot (matrix i) active hw hrowSpace hactiveSpace hrowRead hactRead
      (hmatrix i hi) hactiveValue hword
    have hs : score matrix active cols i ≤ cols :=
      LightBooleanDot.dot_le (matrix i) active (hmatrix i hi) hactiveValue le_rfl
    have hsZ : (score matrix active cols i : ℤ) ≤ lim.word := by
      have hh : score matrix active cols i ≤ lim.space := by omega
      exact (by exact_mod_cast hh : (score matrix active cols i : ℤ) ≤ lim.space).trans hw
    have hsDotZ : (LightBooleanDot.dot (matrix i) active cols : ℤ) ≤ lim.word := hsZ
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      first
        | refine Ends.callToThen (hcall _ (by omega)) ?_ ?_ ?_ ?_
        | refine Ends.callToThen hcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, haddr, LightBooleanDot.time, score, ]; first | omega | (ring_nf; omega)) | omega | (simp [haddr, LightBooleanDot.time, score] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, haddr, LightBooleanDot.time, score] <;> omega)
      on_goal -1 => (rintro r μ₁ ⟨hr,hmem⟩; try with_unfolding_none refine Ends.skip ?_))
    subst μ₁
    (focus
      ((first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_); repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_)
      refine Ends.storeToThen (dst+i) (-(score matrix active cols i : ℤ)) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hr, score, LightBooleanDot.time, ]; first | omega | (ring_nf; omega)) | omega | (simp [hr, score, LightBooleanDot.time] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => ((try have := Std.space_le (by assumption)); (try have := Std.const_le (by assumption)); simp [Limits.Addr, abs_le, -abs_mul, hr, score, LightBooleanDot.time] <;> omega)
      try with_unfolding_none refine Ends.skip ?_)
    refine ⟨by simp,r,Function.update μ' (dst+i) (-(score matrix active cols i : ℤ)),
      by simp [update_frame_setLocal],?_,?_⟩
    · intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · rw [Function.update_of_ne (by omega)]
        exact written j hj
      · simp
    · exact kept.update ⟨by omega,by omega⟩ _
  · rintro _ _ ⟨v,μ',rfl,written,kept⟩
    exact ⟨written,kept⟩
  · rintro i _ _ _ ⟨v,μ',rfl,_,_⟩
    simp

def program : Program := [body 1,LightBooleanDot.body]

theorem program_meets
    {μ : ℕ → ℤ} {src activePtr dst rows cols : ℕ}
    (matrix : ℕ → ℕ → ℕ) (active : ℕ → ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hsrc : src+rows*cols ≤ dst) (hactive : activePtr+cols ≤ dst)
    (hspace : dst+rows ≤ lim.space)
    (hread : ∀ i < rows, ∀ j < cols, μ (src+i*cols+j) = (matrix i j : ℤ))
    (hreadActive : ∀ j < cols, μ (activePtr+j) = (active j : ℤ))
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1)
    (hactiveValue : ∀ j < cols, active j ≤ 1)
    (hword : (1 : ℤ) ≤ lim.word) :
    Meets lim program 0 d [src,activePtr,dst,cols,rows] μ (time rows cols)
      (fun _ μ' => (∀ i < rows, μ' (dst+i) = -(score matrix active cols i : ℤ)) ∧
        SameOutside μ μ' dst rows) :=
  meets rfl rfl matrix active hw hd hsrc hactive hspace hread hreadActive hmatrix hactiveValue hword

end ThreeSum.LightCoverScores
end

section
/-! unit: Submission.ThreeSum.BooleanGreedy (from Submission/Submission/ThreeSum/BooleanGreedy.lean) -/

/-! # Boolean-array semantics of the already specified finite greedy schedule -/

namespace ThreeSum.BooleanGreedy

open Finset
open scoped BigOperators

def covers (matrix : ℕ → ℕ → ℕ) (row col : ℕ) : Prop := matrix row col = 1

instance (matrix : ℕ → ℕ → ℕ) : DecidableRel (covers matrix) :=
  fun _ _ => inferInstanceAs (Decidable (_ = _))

def state (matrix : ℕ → ℕ → ℕ) (rows cols t : ℕ) : Finset ℕ :=
  Cover.greedyState (List.range rows) (covers matrix) (range cols) t

def active (matrix : ℕ → ℕ → ℕ) (rows cols t j : ℕ) : ℕ :=
  if j ∈ state matrix rows cols t then 1 else 0

def choice (matrix : ℕ → ℕ → ℕ) (rows cols t : ℕ) : ℕ :=
  Cover.selectMap (List.range rows) (covers matrix) (state matrix rows cols t)

def choices (matrix : ℕ → ℕ → ℕ) (rows cols t : ℕ) : List ℕ :=
  Cover.greedyChoices (List.range rows) (covers matrix) (range cols) t

theorem state_subset (matrix : ℕ → ℕ → ℕ) (rows cols t : ℕ) :
    state matrix rows cols t ⊆ range cols := Cover.greedyState_subset ..

theorem active_le (matrix : ℕ → ℕ → ℕ) (rows cols t j : ℕ) :
    active matrix rows cols t j ≤ 1 := by unfold active; split <;> omega

theorem active_zero {matrix : ℕ → ℕ → ℕ} {rows cols j : ℕ} (hj : j < cols) :
    active matrix rows cols 0 j = 1 := by simp [active,state,Cover.greedyState,hj]

theorem score_eq_card {matrix : ℕ → ℕ → ℕ} {rows cols row : ℕ}
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1)
    (hrow : row < rows) (t : ℕ) :
    LightCoverScores.score matrix (active matrix rows cols t) cols row =
      ((state matrix rows cols t).filter (covers matrix row)).card := by
  have hset : ((range cols).filter fun j => j ∈ state matrix rows cols t ∧ covers matrix row j) =
      (state matrix rows cols t).filter (covers matrix row) := by
    ext j
    simp only [mem_filter]
    constructor
    · rintro ⟨_,hmem,hcover⟩
      exact ⟨hmem,hcover⟩
    · rintro ⟨hmem,hcover⟩
      exact ⟨state_subset matrix rows cols t hmem,hmem,hcover⟩
  rw [← hset,Finset.card_filter]
  unfold LightCoverScores.score LightBooleanDot.dot
  apply sum_congr rfl
  intro j hj
  have hm := hmatrix row hrow j (mem_range.mp hj)
  by_cases ha : j ∈ state matrix rows cols t <;> by_cases hc : matrix row j = 1
  · simp [active,ha,covers,hc]
  · have hz : matrix row j = 0 := by omega
    simp [active,ha,covers,hc,hz]
  · simp [active,ha,covers,hc]
  · simp [active,ha,covers,hc]

theorem choice_lt {matrix : ℕ → ℕ → ℕ} {rows cols : ℕ} (hrows : 0 < rows) (t : ℕ) :
    choice matrix rows cols t < rows := by
  apply List.mem_range.mp
  exact Cover.selectMap_mem _ (by simpa using hrows.ne') _ _

theorem choice_eq_least {matrix : ℕ → ℕ → ℕ} {rows cols : ℕ}
    (hrows : 0 < rows)
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1) (t : ℕ) :
    choice matrix rows cols t =
      LightMinimum.least (fun i => -(LightCoverScores.score matrix (active matrix rows cols t) cols i : ℤ)) rows := by
  have hf : ∀ i < rows,
      -(((state matrix rows cols t).filter (covers matrix i)).card : ℤ) =
      -(LightCoverScores.score matrix (active matrix rows cols t) cols i : ℤ) := by
    intro i hi
    rw [score_eq_card hmatrix hi t]
  rw [choice,IndexedGreedy.selectMap_indices _ _ hrows]
  have hcongr (f g : ℕ → ℤ) : ∀ n, (∀ i < n, f i = g i) →
      LightMinimum.least f n = LightMinimum.least g n := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro he
      cases n with
      | zero => simp [LightMinimum.least]
      | succ n =>
        have hb := LightMinimum.least_lt g (by omega : 0 < n+1)
        have hi := ih (fun i hi => he i (by omega))
        change (if f (n+1) < f (LightMinimum.least f (n+1)) then n+1 else _) = _
        rw [hi,he (n+1) (by omega),he _ (by omega)]
        rfl
  exact hcongr _ _ rows hf

theorem active_succ {matrix : ℕ → ℕ → ℕ} {rows cols : ℕ}
    (hrows : 0 < rows)
    (hmatrix : ∀ i < rows, ∀ j < cols, matrix i j ≤ 1) (t j : ℕ) (hj : j < cols) :
    active matrix rows cols (t+1) j =
      active matrix rows cols t j * (1-matrix (choice matrix rows cols t) j) := by
  have hm := hmatrix _ (choice_lt (matrix := matrix) (cols := cols) hrows t) j hj
  have hmem : j ∈ state matrix rows cols (t+1) ↔
      j ∈ state matrix rows cols t ∧ ¬covers matrix (choice matrix rows cols t) j :=
    Finset.mem_filter
  by_cases ha : j ∈ state matrix rows cols t <;>
    by_cases hc : matrix (choice matrix rows cols t) j = 1
  · have hn : j ∉ state matrix rows cols (t+1) := fun h => (hmem.mp h).2 hc
    simp only [active,if_neg hn,if_pos ha,hc,Nat.sub_self,Nat.mul_zero]
  · have hz : matrix (choice matrix rows cols t) j = 0 := by omega
    have hn : j ∈ state matrix rows cols (t+1) := hmem.mpr ⟨ha,hc⟩
    simp only [active,if_pos hn,if_pos ha,hz,Nat.sub_zero,Nat.mul_one]
  · have hn : j ∉ state matrix rows cols (t+1) := fun h => ha (hmem.mp h).1
    simp only [active,if_neg hn,if_neg ha,Nat.zero_mul]
  · have hn : j ∉ state matrix rows cols (t+1) := fun h => ha (hmem.mp h).1
    simp only [active,if_neg hn,if_neg ha,Nat.zero_mul]

theorem choices_length (matrix : ℕ → ℕ → ℕ) (rows cols t : ℕ) :
    (choices matrix rows cols t).length = t := Cover.greedyChoices_length ..

theorem choices_succ (matrix : ℕ → ℕ → ℕ) (rows cols t : ℕ) :
    choices matrix rows cols (t+1) = choices matrix rows cols t ++ [choice matrix rows cols t] := rfl

end ThreeSum.BooleanGreedy
end


