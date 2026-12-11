-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_exact_fallback_query_handler
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:54:12.793244+00:00
-- url     : https://prove2.me/submissions/adc7a941-a102-4b0b-981d-5d76e366d05e

import Definitions.hex_cd.hex_55.Def_DynApproxIdx_Main_NativeFallbackQueryHandler
import Theorems.hex_85.hex_37.Thm_DynApproxIdx_Main_native_read_fallback_query_input
import Theorems.hex_9d.hex_18.Thm_DynApproxIdx_Main_native_exact_fallback_preserves_live_state
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFallbackQueryHandler DynApproxIdx.Main.RangeTree.RAM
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
  have le:8*(a.degree+1)≤8*(b.degree+1) := by omega
  exact (Nat.mul_le_mul_right _ le).trans wide


theorem solution : NativeFallbackQueryHandler.Spec := by
  intro σ bits frame B top root inv a b tmp k x names P T tail κ s ready wide R tape pc c entry code start
  let ingest:=NativeFallbackQueryInput.program frame
  let exactQuery:=NativeSnapshotFallback.program
  obtain ⟨codeA,codeB⟩:=splitCode (a:=ingest.emit) (b:=exactQuery.emit) code
  have wideA := widen (σ:=σ) ingest (program frame) (by exact le_max_left ..) wide
  have wideB := widen (σ:=σ) exactQuery (program frame) (by exact le_max_right ..) wide
  obtain ⟨u,read,args,ptr,image,work,tree,words,mode,pat,ui,uo,heapU⟩:=native_read_fallback_query_input.1 (cap σ)
    frame a b tmp root inv k T.length κ P tail s ready.read
  obtain ⟨j,jb,endA,midMatch,earlyA,spaceA⟩:=native_command_link ingest (native_read_fallback_query_input.2 frame) σ bits wideA
    s u (4*P.length+13) read R tape pc c entry codeA start
  let mid:=run R tape c j
  have timeA : j ≤ ingressTime frame P.length := jb
  have inMid : mid.input=tail := midMatch.input.trans ui
  have outMid : mid.output=c.output := midMatch.output.trans (uo.trans start.output.symm)
  obtain ⟨q,answer,qb,correct,endB,ip,ot,preserve,earlyB,spaceB⟩:=native_exact_fallback_preserves_live_state
    σ bits B top root inv a b tmp k x names P T κ u (ready.snapshot u args ptr image work tree words mode pat heapU)
    wideB R tape _ mid endA codeB midMatch
  refine ⟨j+q,answer,by omega,correct,?_,?_,?_,?_,?_,?_⟩
  · rw [consecutive,endB]
    change pc+ingest.emit.size+exactQuery.emit.size=pc+(ingest.emit.size+exactQuery.emit.size)
    omega
  · rw [consecutive,ip,inMid]
  · rw [consecutive,ot,outMid]
  · intro l low pAway sAway workAway
    rw [consecutive]
    apply (preserve l low sAway workAway).trans
    apply BitVec.eq_of_toNat_eq
    have lowWord : l∉NativeFallbackQueryInput.scratch := by simp [NativeFallbackQueryInput.scratch];omega
    exact (midMatch.mem l (Or.inr low)).trans ((heapU l lowWord pAway).trans (start.mem l (Or.inr low)).symm)
  · intro r hr
    by_cases earlier : r < j
    · exact (earlyA r earlier).2.2
    · rw [show r=j+(r-j) by omega,consecutive]
      exact earlyB (r-j) (by omega)
  · intro r hr
    have boundAll : (j : ℕ∞) ≤ (ingressTime frame P.length : ℕ) := ENat.natCast_le_natCast.mpr timeA
    by_cases earlier : r ≤ j
    · have h:=spaceA r earlier
      refine ⟨h.1,h.2.trans ?_⟩
      exact add_le_add_right (ENat.natCast_le_natCast.mpr (by omega : r ≤ ingressTime frame P.length+snapshotTime x T.length+136)) _
    · have join : run R tape c r=run R tape mid (r-j) := by
        rw [←consecutive,show j+(r-j)=r by omega]
      rw [join]
      obtain ⟨same,peak⟩:=spaceB (r-j) (by omega)
      have midPeak := (spaceA j le_rfl).2
      refine ⟨same.trans (spaceA j le_rfl).1,peak.trans ?_⟩
      calc
        usedCells mid + (snapshotTime x T.length+136 : ℕ) ≤
          (usedCells c+(j : ℕ∞))+(snapshotTime x T.length+136 : ℕ) := add_le_add_left midPeak _
        _ ≤ usedCells c+(ingressTime frame P.length+snapshotTime x T.length+136 : ℕ) := by
          rw [add_assoc]
          have tailBound : (j : ℕ∞)+(snapshotTime x T.length+136 : ℕ) ≤
              (ingressTime frame P.length+snapshotTime x T.length+136 : ℕ) := by
            rw [←ENat.coe_add]
            exact ENat.natCast_le_natCast.mpr (by omega)
          exact add_le_add_right tailBound _
