-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_exact_fallback_on_retained_pattern
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T23:05:16.982844+00:00
-- url     : https://prove2.me/submissions/5c5658d8-d25a-4d2a-92eb-db9936dd675d

import Definitions.hex_14.hex_6b.Def_DynApproxIdx_Main_NativeRunStoredFallback
import Theorems.hex_fc.hex_a8.Thm_DynApproxIdx_Main_native_bind_exact_fallback_to_stored_pattern
import Theorems.hex_99.hex_86.Thm_DynApproxIdx_Main_native_prepare_exact_rejected_query_from_live_image
import Theorems.hex_9d.hex_18.Thm_DynApproxIdx_Main_native_exact_fallback_preserves_live_state
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeRunStoredFallback DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeEnterRejectedMode (pattern snapshot scratch)
open DynApproxIdx.Main.NativeFallbackEditFrame (base)
open DynApproxIdx.Main.NativeSnapshotFallback (snapshotTime)
set_option maxHeartbeats 1500000

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega
private theorem splitCode {R pc a b} (code : At R pc ((Block.seq a b).code pc)) :
    At R pc (a.code pc) ∧ At R (pc+a.size) (b.code (pc+a.size)) := by
  have full : At R pc (a.code pc ++ b.code (pc+a.size)) := code
  refine ⟨?_,?_⟩
  · intro j jl
    rw [full j (by simp [lengthCode] at jl ⊢;omega),List.getElem?_append_left jl]
  · intro j jr
    have length := lengthCode a pc
    have h := full (a.size+j) (by simp [lengthCode] at jr ⊢;omega)
    rw [List.getElem?_append_right (by omega),length,Nat.add_sub_cancel_left,←Nat.add_assoc] at h
    exact h
private theorem consecutive {w} (P : Program) (η : ℕ→BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl
private theorem widen {σ bits : ℕ} (a : Cmd) (b : Cmd) (degree : a.degree ≤ b.degree)
    (wide : (8*(b.degree+1))*Nat.clog 2 (σ+3) ≤ bits) : (8*(a.degree+1))*Nat.clog 2 (σ+3) ≤ bits := by
  exact (Nat.mul_le_mul_right _ (by omega : 8*(a.degree+1)≤8*(b.degree+1))).trans wide

theorem solution : NativeRunStoredFallback.Spec := by
  intro σ w U B top inv root k x names P T κ s ready wide R η pc c atPC placed agree
  let exactQuery:=NativeSnapshotFallback.program
  obtain ⟨left,right⟩:=splitCode (a:=control.emit) (b:=exactQuery.emit) placed
  have wideA := widen (σ:=σ) control program (by exact le_max_left ..) wide
  have wideB := widen (σ:=σ) exactQuery program (by exact le_max_right ..) wide
  have readied := native_prepare_exact_rejected_query_from_live_image (cap σ) U B top inv root k x names P T s.input κ
    {s with input:=P++s.input} ready.live
  obtain ⟨u,controls,args,pat,image,work,tree,table,mode,raw,ui,uo,heapU⟩:=native_bind_exact_fallback_to_stored_pattern.1
    (cap σ) base (pattern U inv) (snapshot U inv) (scratch U inv) root inv k T.length κ P s readied.read ready.raw
  obtain ⟨a,ab,midPc,matchState,earlyA,peakA⟩:=native_command_link control (native_bind_exact_fallback_to_stored_pattern.2 base)
    σ w wideA s u 11 controls R η pc c atPC left agree
  let mid:=run R η c a
  have init := readied.snapshot u args pat image work tree table mode raw (fun _ disjoint _=>heapU _ disjoint)
  obtain ⟨b,out,bb,correct,exit,inp,opt,heapB,earlier,peakB⟩:=native_exact_fallback_preserves_live_state
    σ w B top root inv (pattern U inv) (snapshot U inv) (scratch U inv) k x names P T κ u init
    wideB R η _ mid midPc right matchState
  have aFit : a ≤ entryTime := ab
  refine ⟨a+b,out,by omega,correct,?_,?_,?_,?_,?_,?_⟩
  · rw [consecutive,exit]
    change pc+control.emit.size+exactQuery.emit.size=pc+(control.emit.size+exactQuery.emit.size)
    omega
  · rw [consecutive,inp]
    exact matchState.input.trans (ui.trans agree.input.symm)
  · rw [consecutive,opt]
    exact congrArg (·++out) (matchState.output.trans (uo.trans agree.output.symm))
  · intro j lo bApart tmpApart
    rw [consecutive]
    apply (heapB _ lo bApart tmpApart).trans
    apply BitVec.eq_of_toNat_eq
    have no : j∉NativeFallbackQueryInput.scratch := by simp [NativeFallbackQueryInput.scratch];omega
    exact (matchState.mem j (Or.inr lo)).trans ((heapU j no).trans (agree.mem j (Or.inr lo)).symm)
  · intro j lt
    by_cases first : j < a
    · exact (earlyA _ first).2.2
    · rw [show j=a+(j-a) by omega,consecutive]
      exact earlier _ (by omega)
  · intro j bound
    let memory:=snapshotTime x T.length+136
    by_cases first : j ≤ a
    · obtain ⟨coins,mem⟩:=peakA j first
      exact ⟨coins,mem.trans (add_le_add_right (ENat.natCast_le_natCast.mpr (by omega)) _)⟩
    · rw [show j=a+(j-a) by omega,consecutive]
      obtain ⟨coins,peak⟩:=peakB (j-a) (by omega)
      obtain ⟨coinA,memA⟩:=peakA a le_rfl
      refine ⟨coins.trans coinA,peak.trans ?_⟩
      calc
        usedCells mid+(memory : ℕ) ≤ (usedCells c+(a : ℕ))+(memory : ℕ) := add_le_add_left memA _
        _ = usedCells c+(a+memory : ℕ) := by
          symm
          rw [ENat.natCast_add,←add_assoc]
        _ ≤ _ := add_le_add_right (ENat.natCast_le_natCast.mpr (by dsimp [memory];omega)) _
