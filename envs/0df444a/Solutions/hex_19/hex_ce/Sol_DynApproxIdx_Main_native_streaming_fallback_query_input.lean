-- Prove2me | solution 1 for DynApproxIdx.Main.native_streaming_fallback_query_input
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T17:02:32.264907+00:00
-- url     : https://prove2.me/submissions/e4a69187-9851-455f-a441-4b51bb3ff1f6

import Definitions.hex_a0.hex_ef.Def_DynApproxIdx_Main_NativeStreamingFallbackQueryInput
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_cf.hex_08.Thm_DynApproxIdx_Main_native_query_pattern_cutoff
import Theorems.hex_10.hex_59.Thm_DynApproxIdx_Main_native_bounded_pattern_stream

open DynApproxIdx.Main DynApproxIdx.Main.NativeStreamingFallbackQueryInput
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2

private theorem regSmall (r : ℕ) (isReg : r∈NativeFallbackQueryInput.registers) : r<63 := by
  simp [NativeFallbackQueryInput.registers] at isReg
  omega

private theorem restoreControls {R frame : ℕ} {s : NatState} {a b tmp root inv : ℕ}
    (space : 128≤frame) (fit : frame+5<R) (base : s.mem 63=frame)
    (values : ∀x∈[a,b,tmp,root,inv],x<R) (stored : wordsAt s.mem frame [a,b,tmp,root,inv]) :
    ∃v,BEval R (NativeErrataCallFrame.restore 0 NativeFallbackQueryInput.registers) s 5 v ∧
      v.mem 16=a ∧ v.mem 17=b ∧ v.mem 37=tmp ∧ v.mem 40=root ∧ v.mem 48=inv ∧
      v.input=s.input ∧ v.output=s.output ∧
      ∀j,j∉NativeFallbackQueryInput.registers → v.mem j=s.mem j := by
  obtain ⟨v,run,values,baseV,ip,op,pres⟩ :=
    native_save_and_restore_errata_call_frame.2.1 R frame 0 NativeFallbackQueryInput.registers
      [a,b,tmp,root,inv] s space (by simpa [NativeFallbackQueryInput.registers] using fit) base
      rfl (by decide) (by intro r h; exact regSmall r h) values stored
  have h16 : v.mem 16=a := values 0 16 a (by decide) (by simp)
  have h17 : v.mem 17=b := values 1 17 b (by decide) (by simp)
  have h37 : v.mem 37=tmp := values 2 37 tmp (by decide) (by simp)
  have h40 : v.mem 40=root := values 3 40 root (by decide) (by simp)
  have h48 : v.mem 48=inv := values 4 48 inv (by decide) (by simp)
  exact ⟨v,run,h16,h17,h37,h40,h48,ip,op,pres⟩

theorem solution : NativeStreamingFallbackQueryInput.Spec := by
  constructor
  · intro R frame a b tmp root inv k n κ P tail s ready
    obtain ⟨frameLo,frameFit⟩ := ready.frameBounds
    obtain ⟨len,tag,text,budget⟩ := ready.encoded
    let u := s.put 63 frame
    have begin : BEval R (.set 63 (.lit frame)) s 1 u := .set (by change frame<R; omega)
    have baseU : u.mem 63=frame := by simp [u,NatState.put]
    have carry (j : ℕ) (h : j≠63) : u.mem j=s.mem j := by simp [u,NatState.put,Function.update_of_ne h]
    have vals : ∀j∈[a,b,tmp,root,inv], j<R := by
      intro j hj
      exact ready.values j (by simp at hj ⊢; tauto)
    obtain ⟨v,restore,h16,h17,h37,h40,h48,vi,vo,preserve⟩ := restoreControls frameLo frameFit baseU vals
      (by intro i hi; simpa using (carry (frame+i) (by omega)).trans (ready.config i hi))
    have regPres (j : ℕ) (h : j∉NativeFallbackQueryInput.registers) (h63 : j≠63) : v.mem j=s.mem j :=
      (preserve j h).trans (carry j h63)
    have vlen : v.mem 0=P.length := (regPres 0 (by simp [NativeFallbackQueryInput.registers]) (by decide)).trans len
    have vtag : v.mem 4=2+κ.code := (regPres 4 (by simp [NativeFallbackQueryInput.registers]) (by decide)).trans tag
    have vn : v.mem 5=n := (regPres 5 (by simp [NativeFallbackQueryInput.registers]) (by decide)).trans text
    have vk : v.mem 6=k := (regPres 6 (by simp [NativeFallbackQueryInput.registers]) (by decide)).trans budget
    have vbase : v.mem 16=a := h16
    obtain ⟨w,cutRun,cutState,wi,wo,cutFrame⟩ :=
      native_query_pattern_cutoff.1 R n k κ v
        ⟨⟨by omega,ready.values n (by simp),ready.values k (by simp)⟩,⟨vtag,vn,vk⟩⟩
    have wcut : w.mem 7=cutoff κ n k := by simpa [cutoff] using cutState
    have wlen : w.mem 0=P.length := by simpa using (cutFrame 0 (by decide : 0≠7)).trans vlen
    have wbase : w.mem 16=a := by simpa using (cutFrame 16 (by decide : 16≠7)).trans vbase
    have wInput : w.input=P++tail := wi.trans (vi.trans ready.dataIn)
    have pin : NativeBoundedPatternStream.Input R a (cutoff κ n k) P tail w :=
      ⟨⟨by omega,ready.bufferBase,ready.sizeBound.2⟩,ready.sizeBound.1,ready.boundedBuffer,wlen,wcut,wbase,wInput,ready.letters⟩
    by_cases long : cutoff κ n k<P.length
    ·
      obtain ⟨d,run,flag,di,doo,parserFrame⟩ :=
        (native_bounded_pattern_stream.1 R a (cutoff κ n k) P tail w pin).1 long
      have allRun : BEval R (program frame) s (6+(2+(3*P.length+5))) d := by
        simpa [program,NativeFallbackQueryInput.bind] using
          (show BEval R (Cmd.seq (Cmd.seq (.set 63 (.lit frame)) (NativeErrataCallFrame.restore 0 NativeFallbackQueryInput.registers))
            (Cmd.seq NativeQueryPatternCutoff.program NativeBoundedPatternBuffer.program)) s
            (6+(2+(3*P.length+5))) d from .seq (.seq begin restore) (.seq cutRun run))
      refine ⟨3*P.length+13,d,by omega,by simpa [show 6+(2+(3*P.length+5))=3*P.length+13 by omega] using allRun,?_,di,?_⟩
      · exact Or.inl ⟨long,flag⟩
      · calc d.output=w.output := doo
          _=v.output := wo
          _=u.output := vo
          _=s.output := rfl
    · have short : P.length≤cutoff κ n k := by omega
      obtain ⟨d,run,flag,words,di,doo,parserFrame⟩ :=
        (native_bounded_pattern_stream.1 R a (cutoff κ n k) P tail w pin).2 short
      have allRun : BEval R (program frame) s (6+(2+(4*P.length+5))) d := by
        simpa [program,NativeFallbackQueryInput.bind] using
          (show BEval R (Cmd.seq (Cmd.seq (.set 63 (.lit frame)) (NativeErrataCallFrame.restore 0 NativeFallbackQueryInput.registers))
            (Cmd.seq NativeQueryPatternCutoff.program NativeBoundedPatternBuffer.program)) s
            (6+(2+(4*P.length+5))) d from .seq (.seq begin restore) (.seq cutRun run))
      refine ⟨4*P.length+13,d,by rfl,by simpa [show 6+(2+(4*P.length+5))=4*P.length+13 by omega] using allRun,?_,di,?_⟩
      · exact Or.inr ⟨short,flag,words⟩
      · calc d.output=w.output := doo
          _=v.output := wo
          _=u.output := vo
          _=s.output := rfl
  · intro frame
    change (NativeFallbackQueryInput.bind frame).room ∧
      (NativeQueryPatternCutoff.program.room ∧ NativeBoundedPatternBuffer.program.room)
    constructor
    · constructor
      · simp [NativeFallbackQueryInput.bind,Cmd.room,Expr.need]
      · exact (native_save_and_restore_errata_call_frame.2.2 0 NativeFallbackQueryInput.registers
          (by intro r hr; exact regSmall r hr)).2
    · constructor
      · dsimp [NativeQueryPatternCutoff.program,Cmd.room,Expr.need]
        decide
      · exact native_bounded_pattern_stream.2
