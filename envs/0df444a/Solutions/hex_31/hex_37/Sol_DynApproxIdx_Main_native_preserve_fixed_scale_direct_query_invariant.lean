-- Prove2me | solution 1 for DynApproxIdx.Main.native_preserve_fixed_scale_direct_query_invariant
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:51:07.107011+00:00
-- url     : https://prove2.me/submissions/0be027fa-06e1-473a-88c0-bc9463a1b614

import Definitions.hex_21.hex_cd.Def_DynApproxIdx_Main_NativeDirectFixedScaleInvariant

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeDirectFixedScaleInvariant
open DynApproxIdx.Main.FixedScaleDispatch (Header charge overhead)
open DynApproxIdx.Main.FixedScaleController (header)
open DynApproxIdx.Main.NativeAssembleCoinFixedScale (Handoff)

private theorem unchanged (σ : List Op) (i : ℕ) (κ : QKind) (pat : List ℕ)
    (present : σ[i]?=some (.qry κ pat)) :
    textAt σ (i+1)=textAt σ i ∧ editHistory σ (i+1)=editHistory σ i := by
  have within := List.getElem?_eq_some_iff.mp present
  obtain ⟨index,value⟩:=within
  have prefixEq := List.take_succ_eq_append_getElem index
  rw [value] at prefixEq
  simp [textAt,editHistory,prefixEq,isEdit,Op.apply]

private theorem cardinal (out : List ℕ) (S : Set ℕ) (nodup : out.Nodup)
    (correct : ∀j,j∈out ↔ j∈S) : S.ncard=out.length := by
  have setEq : (out.toFinset : Set ℕ)=S := by
    ext x;simpa using correct x
  rw [←setEq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nodup]

private theorem charge_le (σ : List Op) (k i : ℕ) (κ : QKind) (pat : List ℕ) (count : ℕ)
    (present : σ[i]?=some (.qry κ pat))
    (direct : directCount k (textAt σ i).length pat.length κ=some count)
    (actual : AnswerOK k pat (textAt σ i) (List.range count).reverse κ) :
    (pat.length+count : ℝ) ≤ queryCharge k σ i+1 := by
  unfold queryCharge
  rw [present]
  cases κ with
  | oneH =>
    have small : count≤1 := by
      unfold directCount at direct
      split at direct <;> (try split at direct) <;> simp_all <;> omega
    have sc : (count : ℝ)≤1 := by exact_mod_cast small
    dsimp;linarith
  | oneE =>
    have small : count≤1 := by
      unfold directCount at direct
      split at direct <;> (try split at direct) <;> simp_all <;> omega
    have sc : (count : ℝ)≤1 := by exact_mod_cast small
    dsimp;linarith
  | allH =>
    have n := cardinal _ _ actual.1 actual.2
    rw [List.length_reverse,List.length_range] at n
    dsimp
    rw [n]
    linarith
  | allE =>
    have n := cardinal _ _ actual.1 actual.2
    rw [List.length_reverse,List.length_range] at n
    have scaled : (count : ℝ) ≤ (3:ℝ)^k*(count : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ)≤3)) (by positivity : 0≤(count : ℝ))
    dsimp
    rw [n]
    linarith

theorem solution : NativeDirectFixedScaleInvariant.Spec := by
  intro w image σ k entry upd hard i κ pat count space F C v u stable present direct before handoff cMin base
  obtain ⟨sameText,sameEdits⟩:=unchanged σ i κ pat present
  obtain ⟨pc,input,head,img⟩:=before
  obtain ⟨result,coins,peak⟩:=handoff
  have answer:=result.2.2.2
  change (match directCount k (textAt σ i).length pat.length κ with
  | none => _
  | some count => _) at answer
  rw [direct] at answer
  obtain ⟨last,done,printed,exactAnswer,advanced,frame⟩:=answer
  have headEnd : Header u k (textAt σ (i+1)).length (i+1) := by
    unfold Header at *
    rw [sameText,frame header (by decide) (by decide),frame (header+3) (by decide) (by decide)]
    exact ⟨head.1,head.2.1,advanced⟩
  refine ⟨⟨last,done,headEnd,?_⟩,?_⟩
  · rw [sameEdits,sameText,coins]
    exact stable _ _ _ _ _ img frame
  · have extras := charge_le σ k i κ pat count present direct exactAnswer
    have qNonnegative : 0 ≤ queryCharge k σ i := by
      unfold queryCharge
      rw [present]
      cases κ <;> dsimp <;> positivity
    have mul := mul_le_mul_of_nonneg_right cMin qNonnegative
    have ee : charge k (textAt σ i).length (.qry κ pat)=pat.length+count := by simp [charge,direct]
    rw [ee]
    push_cast
    linarith
