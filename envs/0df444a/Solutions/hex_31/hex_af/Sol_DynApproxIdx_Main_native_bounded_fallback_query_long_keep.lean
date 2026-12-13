-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_query_long_keep
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T17:55:49.087215+00:00
-- url     : https://prove2.me/submissions/67c96fef-cfb7-4891-9654-9dc86eb2fe00

import Definitions.hex_96.hex_87.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryLongKeep
import Theorems.hex_cf.hex_08.Thm_DynApproxIdx_Main_native_query_pattern_cutoff
import Theorems.hex_5c.hex_2b.Thm_DynApproxIdx_Main_native_drain_pattern_input
import Theorems.hex_ee.hex_d2.Thm_DynApproxIdx_Main_native_empty_answer_skip

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackQueryLongKeep
open DynApproxIdx.Main.NativeBoundedFallbackQueryRAM (Input program fallbackTime)
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (route program)
open DynApproxIdx.Main.NativeQueryPatternCutoff
open DynApproxIdx.Main.NativeDrainPatternInput
open DynApproxIdx.Main.NativeEmptyAnswerSkip
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (hr : r<64) (hv : s.mem r=v) (bound : v<R) :
    val R s (reg r) v := ⟨hv,Or.inl hr,hv ▸ bound⟩
private theorem yesVal {R s a b av bv c d n t} (ha : val R s a av) (hb : val R s b bv)
    (lt : av<bv) (run : BEval R c s n t) : BEval R (.ifLt a b c d) s (1+n) t :=
  .yes ⟨ha.2,hb.2⟩ (ha.1 ▸ hb.1 ▸ lt) run

theorem solution : NativeBoundedFallbackQueryLongKeep.Spec := by
  intro R frame B top root inv a b tmp k x names P T tail κ s input long
  obtain ⟨read,_snapshot⟩ := input
  obtain ⟨frameBounds,_base,buff,config,encoded,values,dataIn,letters,sizeBound⟩ := read
  obtain ⟨len,tag,text,budget⟩ := encoded
  obtain ⟨c,cutRun,cutState,cutIn,cutOut,cutFrame⟩ :=
    native_query_pattern_cutoff.1 R T.length k κ s
      ⟨⟨by omega,values T.length (by simp),values k (by simp)⟩,⟨tag,text,budget⟩⟩
  have c0 : c.mem 0=P.length := (cutFrame 0 (by decide)).trans len
  have c4 : c.mem 4=2+κ.code := (cutFrame 4 (by decide)).trans tag
  have c5 : c.mem 5=T.length := (cutFrame 5 (by decide)).trans text
  have c6 : c.mem 6=k := (cutFrame 6 (by decide)).trans budget
  have cInput : c.input=P++tail := cutIn.trans dataIn
  have cOutput : c.output=s.output := cutOut
  have cutValue : c.mem 7=NativeBoundedFallbackQueryInput.cutoff κ T.length k := by
    simpa [NativeBoundedFallbackQueryInput.cutoff] using cutState
  have condCut := regVal c 7 (NativeBoundedFallbackQueryInput.cutoff κ T.length k) (by decide) cutValue sizeBound.2
  have condLen := regVal c 0 P.length (by decide) c0 sizeBound.1
  let g:=c.put 58 1
  have setG : BEval R (.set 58 1) c 1 g := .set (by change 1<R; omega)
  have g0 : g.mem 0=P.length := by simpa [g,NatState.put] using c0
  have gInput : g.input=P++tail := by simpa [g,NatState.put] using cInput
  obtain ⟨u,drain,done,di,doo,frameD⟩ := native_drain_pattern_input.1 R P tail g
    (by omega) sizeBound.1 g0 gInput letters
  have routeRun : BEval R (route frame) c (1+(1+(3*P.length+2))) u :=
    yesVal condCut condLen long (.seq setG drain)
  have ingest : BEval R (NativeBoundedFallbackQueryInput.program frame) s (3*P.length+6) u := by
    change BEval R (.seq NativeQueryPatternCutoff.program (route frame)) s _ u
    rw [show 3*P.length+6=2+(1+(1+(3*P.length+2))) by omega]
    exact Executes.seq (a:=NativeQueryPatternCutoff.program) (b:=route frame)
      (s:=s) (u:=c) (t:=u) (m:=2) (n:=1+(1+(3*P.length+2))) cutRun routeRun
  have flag : u.mem 58=1 := by
    have h58 : 58∉NativeDrainPatternInput.scratch := by simp [NativeDrainPatternInput.scratch]
    calc u.mem 58=g.mem 58 := frameD 58 h58
      _=1 := by simp [g,NatState.put]
  have regs : 64<R ∧ T.length<R ∧ k<R := by
    refine ⟨by omega,values T.length (by simp),values k (by simp)⟩
  obtain ⟨v,skip,answer,identity⟩ := native_empty_answer_skip.1 R T.length k P T κ u
    ⟨⟨regs.1,rfl,regs.2.2⟩,flag,long⟩
  have run : BEval R (NativeBoundedFallbackQueryRAM.program frame) s (3*P.length+7) v := by
    change BEval R (.seq (NativeBoundedFallbackQueryInput.program frame)
      NativeEmptyAnswerSkip.program) s _ v
    rw [show 3*P.length+7=(3*P.length+6)+1 by omega]
    exact Executes.seq (a:=NativeBoundedFallbackQueryInput.program frame)
      (b:=NativeEmptyAnswerSkip.program) (s:=s) (u:=u) (t:=v)
      (m:=3*P.length+6) (n:=1) ingest skip
  refine ⟨3*P.length+7,v,?_,run,answer,?_,?_,?_⟩
  · simp [fallbackTime]
    omega
  · simpa [identity] using di
  · simpa [identity,doo,cOutput]
  · intro j hj
    have jNotCut : j≠7 := by omega
    have jNotFlag : j≠58 := by omega
    have jNotDrain : j∉NativeDrainPatternInput.scratch := by
      simp [NativeDrainPatternInput.scratch]
      omega
    calc v.mem j=u.mem j := by simpa [identity] using rfl
      _=g.mem j := frameD j jNotDrain
      _=c.mem j := by simp [g,NatState.put,Function.update_of_ne jNotFlag]
      _=s.mem j := cutFrame j jNotCut
