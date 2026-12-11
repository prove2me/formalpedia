-- Prove2me | solution 1 for DynApproxIdx.Main.native_fallback_reentry
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T10:50:53.972575+00:00
-- url     : https://prove2.me/submissions/591a2ba2-98f5-411f-84d5-a15ae5b8c8da

import Definitions.hex_68.hex_ef.Def_DynApproxIdx_Main_NativeFallbackReentry
import Theorems.hex_b1.hex_51.Thm_DynApproxIdx_Main_native_fallback_ledger_query
import Theorems.hex_bf.hex_4a.Thm_DynApproxIdx_Main_native_fallback_ledger_edit

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFallbackReentry
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc)
open DynApproxIdx.Main.NativeLetterIngress (Edit)

theorem runAdd {w : ℕ} (P : Program) (η : ℕ→BitVec w) (c : Config w) (a b : ℕ) :
    run P η c (a+b)=run P η (run P η c a) b := by
  unfold run;rw [add_comm,Function.iterate_add_apply]

theorem solution : NativeFallbackReentry.Spec := by
  intro levels power goodEdit goodQuery k σ w sc M X E N C image η good space budget i o u u' c₁ next T R
    fits notGood inImage room direct hrun early₁ space₁ outEq res hdr fb
  let v' : Config w:={u' with pc:=startPc levels power,input:=[]}
  have inv' : NativeDirectFixedScaleInvariant.Invariant image σ k next i v' :=
    ⟨rfl,rfl,hdr,inImage _ _ _ _ fb⟩
  have sp' : LeReal (usedCells u') space := by
    have := space₁ c₁ le_rfl;rwa [hrun] at this
  have hand : NativeAssembleCoinFixedScale.Handoff next (endPc next) (NativeFallbackQueryOperation.hardPc levels power goodEdit)
      k i o T space v' u' := ⟨res,rfl,sp'⟩
  have tail : NativeAssembleFixedScale.RunHandler R η (NativeDirectFixedScaleInvariant.Invariant image σ k next) i k T o space budget good u' := by
    cases o with
    | ins p a =>
      exact native_fallback_ledger_edit levels power goodEdit goodQuery k σ w sc M X E N C image η good space budget i p
        (.insertion a) v' u' fits notGood inImage room inv' fb hand
    | del p =>
      exact native_fallback_ledger_edit levels power goodEdit goodQuery k σ w sc M X E N C image η good space budget i p
        .deletion v' u' fits notGood inImage room inv' fb hand
    | qry κ P =>
      exact native_fallback_ledger_query levels power goodEdit goodQuery k σ w sc M X E N C image η good space budget i κ P
        v' u' fits (direct κ P rfl) notGood inImage room inv' fb hand
  obtain ⟨t,out,done,early,sp,I,dOut,ok,_⟩:=tail
  have at_ (j : ℕ) : run R η u (c₁+j)=run R η u' j := by rw [runAdd,hrun]
  refine ⟨c₁+t,out,?_,?_,?_,?_,?_,ok,fun g=>absurd g notGood⟩
  · rw [at_];exact done
  · intro j hj
    by_cases h : j < c₁
    · exact early₁ j h
    · obtain ⟨j',rfl⟩:=Nat.exists_eq_add_of_le (not_lt.mp h)
      rw [at_];exact early j' (by omega)
  · intro j hj
    by_cases h : j ≤ c₁
    · exact space₁ j h
    · obtain ⟨j',rfl⟩:=Nat.exists_eq_add_of_le (le_of_lt (not_le.mp h))
      rw [at_];exact sp j' (by omega)
  · rw [at_];exact I
  · rw [at_,dOut,outEq]
