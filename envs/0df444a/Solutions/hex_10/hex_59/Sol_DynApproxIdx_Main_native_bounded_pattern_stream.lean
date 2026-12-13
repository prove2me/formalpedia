-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_pattern_stream
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T15:47:55.596378+00:00
-- url     : https://prove2.me/submissions/aebed969-e6f3-478d-b5e2-084afddc8aa5

import Definitions.hex_fe.hex_52.Def_DynApproxIdx_Main_NativeBoundedPatternStream
import Theorems.hex_5c.hex_2b.Thm_DynApproxIdx_Main_native_drain_pattern_input
import Theorems.hex_5f.hex_e8.Thm_DynApproxIdx_Main_native_read_raw_query_pattern

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedPatternStream
open DynApproxIdx.Main.NativeBoundedPatternBuffer
open DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000

private structure LocalVal (R : ℕ) (s : NatState) (e : DynApproxIdx.Main.RangeTree.RAM.Expr) (x : ℕ) : Prop where
  eval : e.eval s.mem=x
  small : e.small R s.mem

private theorem varVal {R : ℕ} (s : NatState) (r v : ℕ) (hr : r<64)
    (hv : s.mem r=v) (bound : v<R) : LocalVal R s (reg r) v := ⟨hv,Or.inl hr,hv ▸ bound⟩
private theorem literalVal {R : ℕ} (s : NatState) (x : ℕ) (bound : x<R) : LocalVal R s (.lit x) x := ⟨rfl,bound⟩
private theorem yesVal {R : ℕ} {s : NatState} {a b : DynApproxIdx.Main.RangeTree.RAM.Expr} {av bv : ℕ}
    {c d : Cmd} {n : ℕ} {t : NatState} (ha : LocalVal R s a av) (hb : LocalVal R s b bv)
    (lt : av<bv) (run : BEval R c s n t) : BEval R (.ifLt a b c d) s (1+n) t :=
  .yes ⟨ha.small,hb.small⟩ (ha.eval ▸ hb.eval ▸ lt) run
private theorem noVal {R : ℕ} {s : NatState} {a b : DynApproxIdx.Main.RangeTree.RAM.Expr} {av bv : ℕ}
    {c d : Cmd} {n : ℕ} {t : NatState} (ha : LocalVal R s a av) (hb : LocalVal R s b bv)
    (le : bv≤av) (run : BEval R d s n t) : BEval R (.ifLt a b c d) s (1+n) t :=
  .no ⟨ha.small,hb.small⟩ (ha.eval ▸ hb.eval ▸ le) run

theorem solution : NativeBoundedPatternStream.Spec := by
  constructor
  · intro R base cutoff P tail s input
    rcases input with ⟨⟨regBound,baseBound,cutBound⟩,lenBound,bufferBound,length,threshold,buffer,dataIn,letters⟩
    have gcut := varVal s 7 cutoff (by decide) threshold cutBound
    have glen := varVal s 0 P.length (by decide) length lenBound
    constructor
    · intro long
      let g:=s.put 58 1
      have gmem : ∀j,j≠58 → g.mem j=s.mem j := by
        intro j hj; simp [g,NatState.put,Function.update_of_ne hj]
      have setG : BEval R (.set 58 1) s 1 g := .set (by change 1<R; omega)
      have gateRun : BEval R gate s 2 g := by
        exact yesVal gcut glen long setG
      have gLen : g.mem 0=P.length := by simpa [g,NatState.put] using length
      have gInput : g.input=P++tail := by change s.input=P++tail; exact dataIn
      have gLetters : ∀j∈P,j<R := letters
      obtain ⟨d,drain,done,di,doo,frame⟩ :=
        (native_drain_pattern_input.1 R P tail g regBound lenBound gLen gInput gLetters)
      have zero := literalVal (R:=R) g 0 (by omega)
      have flag := varVal (R:=R) g 58 1 (by decide) (by simp [g,NatState.put]) (by omega)
      have routeRun : BEval R route g (1+(3*P.length+2)) d :=
        yesVal zero flag (by norm_num) drain
      refine ⟨d,?_⟩
      constructor
      · simpa only [program,show 2+(1+(3*P.length+2))=3*P.length+5 by omega] using
          (show BEval R program s (2+(1+(3*P.length+2))) d from .seq gateRun routeRun)
      constructor
      · have no58 : 58∉NativeDrainPatternInput.scratch := by simp [NativeDrainPatternInput.scratch]
        rw [frame 58 no58]
        simp [g,NatState.put]
      constructor
      · exact di
      constructor
      · calc
          d.output = g.output := doo
          _ = s.output := by rfl
      · intro j hj
        have parts : j≠0 ∧ j≠7 ∧ j≠58 ∧ j≠61 ∧ j≠62 ∧ j≠64 ∧ j≠65 := by
          simpa [scratch] using hj
        have jnot : j∉NativeDrainPatternInput.scratch := by
          simp [NativeDrainPatternInput.scratch]
          omega
        have dj := frame j jnot
        rw [dj]
        exact gmem j parts.2.2.1
    · intro short
      let g:=s.put 58 0
      have gmem : ∀j,j≠58 → g.mem j=s.mem j := by
        intro j hj; simp [g,NatState.put,Function.update_of_ne hj]
      have setG : BEval R (.set 58 0) s 1 g := .set (by change 0<R; omega)
      have gateRun : BEval R gate s 2 g := by
        exact noVal gcut glen (by omega) setG
      have gLen : g.mem 0=P.length := by simpa [g,NatState.put] using length
      have gInput : g.input=P++tail := by change s.input=P++tail; exact dataIn
      have gBase : g.mem 16=base := by simpa [g,NatState.put] using buffer
      have shortBuffer := bufferBound short
      obtain ⟨d,copy,words,cursor,di,frame⟩ :=
        (native_read_raw_query_pattern.1 R base P tail g baseBound shortBuffer gBase gLen gInput letters)
      have zero := literalVal (R:=R) g 0 (by omega)
      have flag := varVal (R:=R) g 58 0 (by decide) (by simp [g,NatState.put]) (by omega)
      have routeRun : BEval R route g (1+(4*P.length+2)) d :=
        noVal zero flag (by omega) copy
      refine ⟨d,?_⟩
      constructor
      · simpa only [program,show 2+(1+(4*P.length+2))=4*P.length+5 by omega] using
          (show BEval R program s (2+(1+(4*P.length+2))) d from .seq gateRun routeRun)
      constructor
      · have dflag : d.mem 58=g.mem 58 := by
          have h : NativeRawPatternInput.preserves base P.length 58 := by
            change 58≠61 ∧ 58≠62 ∧ (58<base ∨ base+P.length≤58)
            omega
          exact frame.2 58 h
        simpa [g,NatState.put] using dflag
      constructor
      · exact words
      constructor
      · exact di
      constructor
      · calc
          d.output = g.output := frame.1
          _ = s.output := by rfl
      · intro j h58 h61 h62 outside
        have hp : NativeRawPatternInput.preserves base P.length j := ⟨h61,h62,outside⟩
        have preserved := frame.2 j hp
        rw [preserved]
        exact gmem j h58
  · constructor
    · dsimp [gate,Cmd.room,Expr.need]
      decide
    · dsimp [route,Cmd.room,Expr.need]
      exact ⟨by decide,native_drain_pattern_input.2,native_read_raw_query_pattern.2⟩
