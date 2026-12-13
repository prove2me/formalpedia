-- Prove2me | solution 1 for DynApproxIdx.Main.native_streaming_long_fallback_physical_flag
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T19:17:54.017803+00:00
-- url     : https://prove2.me/submissions/c06d6819-2903-42ad-b327-e52f9ce10015

import Definitions.hex_43.hex_fd.Def_DynApproxIdx_Main_NativeStreamingLongFallbackPhysicalFlag
import Theorems.hex_5c.hex_2b.Thm_DynApproxIdx_Main_native_drain_pattern_input
import Theorems.hex_bd.hex_fa.Thm_DynApproxIdx_Main_native_oversized_query_answer_empty
import Theorems.hex_c3.hex_28.Thm_DynApproxIdx_Main_native_command_fixed_store_space

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeStreamingLongFallbackPhysicalFlag
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (Input)
open DynApproxIdx.Main.NativeDrainPatternInput
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.CommandStoreFrame (Safe)
set_option maxHeartbeats 1500000

private def NoStore : Cmd → Prop
  | .skip | .set _ _ | .read _ | .write _ => True
  | .store _ _ => False
  | .seq a b | .ifLt _ _ a b => NoStore a ∧ NoStore b
  | .whileLt _ _ a => NoStore a

private theorem noStoreSafe (c : Cmd) (h : NoStore c) :
    Safe (fun _ : ℕ→ℕ => True) (∅ : Finset ℕ) c := by
  induction c with
  | skip => trivial
  | set r e => intro m _; trivial
  | store a e => simp [NoStore] at h
  | read r => intro m _ x; trivial
  | write e => trivial
  | seq a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | ifLt a b x y ihx ihy => exact ⟨ihx h.1,ihy h.2⟩
  | whileLt a b x ih => exact ih h

theorem solution : NativeStreamingLongFallbackPhysicalFlag.Spec := by
  intro σ w frame a b tmp root inv k n P T tail κ s input nEq long wide
    R η pc c entry code start
  have Rlarge : 128<cap σ := by
    have ba:=input.bufferBase
    have br:=input.boundedBuffer
    omega
  obtain ⟨frameBounds,bufferBase,buff,config,encoded,values,dataIn,letters,sizeBound⟩:=input
  obtain ⟨len,tag,text,kval⟩:=encoded
  let g:=s.put 58 1
  have setG : BEval (cap σ) (.set 58 1) s 1 g := .set (by change 1<cap σ;omega)
  have g0 : g.mem 0=P.length := by simpa [g,NatState.put] using len
  have gInput : g.input=P++tail := by simpa [g,NatState.put] using dataIn
  obtain ⟨u,drain,done,inputU,outputU,frameU⟩ :=
    native_drain_pattern_input.1 (cap σ) P tail g (by omega) sizeBound.1 g0 gInput letters
  have eval : BEval (cap σ) NativeStreamingLongFallbackPhysicalFlag.program s (3*P.length+3) u := by
    change BEval (cap σ) (.seq (.set 58 1) NativeDrainPatternInput.program) s _ u
    rw [show 3*P.length+3=1+(3*P.length+2) by omega]
    exact Executes.seq setG drain
  have flag : u.mem 58=1 := by
    have noFlag : 58∉NativeDrainPatternInput.scratch := by simp [NativeDrainPatternInput.scratch]
    calc u.mem 58=g.mem 58 := frameU 58 noFlag
      _=1 := by simp [g,NatState.put]
  have answer : AnswerOK k P T [] κ := by
    apply native_oversized_query_answer_empty
    · intro kind
      cases κ with
      | oneH => simpa [NativeBoundedFallbackQueryInput.cutoff,ShortWindow.canEdit,nEq] using long
      | allH => simpa [NativeBoundedFallbackQueryInput.cutoff,ShortWindow.canEdit,nEq] using long
      | oneE => simp at kind
      | allE => simp at kind
    · intro kind
      cases κ with
      | oneH => simp at kind
      | allH => simp at kind
      | oneE => simpa [NativeBoundedFallbackQueryInput.cutoff,ShortWindow.canEdit,nEq] using long
      | allE => simpa [NativeBoundedFallbackQueryInput.cutoff,ShortWindow.canEdit,nEq] using long
  let layout : (ℕ→ℕ)→Prop := fun _=>True
  have noStore : NoStore NativeStreamingLongFallbackPhysicalFlag.program := by
    simp [NoStore,NativeStreamingLongFallbackPhysicalFlag.program,NativeDrainPatternInput.program,NativeDrainPatternInput.loop,
      NativeDrainPatternInput.step,incr]
  have safe : Safe layout (∅ : Finset ℕ) NativeStreamingLongFallbackPhysicalFlag.program :=
    noStoreSafe NativeStreamingLongFallbackPhysicalFlag.program noStore
  have room : NativeStreamingLongFallbackPhysicalFlag.program.room := by
    simp [NativeStreamingLongFallbackPhysicalFlag.program,Cmd.room,Expr.need]
    exact native_drain_pattern_input.2
  obtain ⟨ticks,tickBound,pcEnd,matchesOut,layoutOut,progress,usage⟩ :=
    native_command_fixed_store_space NativeStreamingLongFallbackPhysicalFlag.program σ w layout ∅ s u (3*P.length+3)
      (by trivial) safe room wide eval R η pc c entry code start
  refine ⟨ticks,tickBound,answer,pcEnd,?_,?_,?_,?_,?_,?_⟩
  · calc
      (run R η c ticks).input=u.input := matchesOut.input
      _=tail := inputU
  · calc
      (run R η c ticks).output=u.output := matchesOut.output
      _=s.output := outputU
      _=c.output := by simpa [view] using start.output.symm
  · have low : 58<64 := by decide
    calc
      ((run R η c ticks).mem 58).toNat = u.mem 58 := matchesOut.mem 58 (Or.inl low)
      _ = 1 := flag
  · intro j hj
    have ns : j∉NativeDrainPatternInput.scratch := by
      simp [NativeDrainPatternInput.scratch] at *
      omega
    calc
      ((run R η c ticks).mem j).toNat = u.mem j := matchesOut.mem j (Or.inr hj)
      _ = g.mem j := frameU j ns
      _ = s.mem j := by simp [g,NatState.put, show j≠58 by omega]
      _ = (c.mem j).toNat := (start.mem j (Or.inr hj)).symm
  · exact fun j hj=>(progress j hj).2.2
  · intro j hj
    constructor
    · exact (usage j hj).1
    · simpa using (usage j hj).2.2
