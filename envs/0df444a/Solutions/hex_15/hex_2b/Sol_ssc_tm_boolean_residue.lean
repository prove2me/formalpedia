-- Prove2me | solution 1 for ssc_tm_boolean_residue
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:47.696967+00:00
-- url     : https://prove2.me/submissions/7451215b-80cd-476d-95b2-9c0eb153c332

import Definitions.hex_60.hex_e6.Def_SscBooleanRecordMachine
import Theorems.hex_e2.hex_7a.Thm_ssc_tm_segment
import Theorems.hex_f6.hex_45.Thm_ssc_tm_boolean_record_write
open Ssc

private theorem tapeWord (out : List Bool) (L R : List Symbol) :
    outputAt (q:=8) ⟨8,Turing.Tape.mk₂ L (out.map bit++Symbol.sep::R)⟩ out := by
  constructor
  · intro i
    have len : i.val<(out.map bit).length := by simpa using i.isLt
    simp only [Turing.Tape.mk₂,Turing.Tape.mk'_nth_nat,Turing.ListBlank.nth_mk,List.getI_eq_getElem?_getD]
    rw [List.getElem?_append_left len]
    simp [bit]
  · simp [Turing.Tape.mk₂,Turing.Tape.mk'_nth_nat,Turing.ListBlank.nth_mk,List.getI_eq_getElem?_getD]

theorem solution (b : Bool) (k : ℕ) :
    Ssc.HaltsUsing Ssc.booleanRecordMachine (Ssc.bit b::Ssc.unary (k+1)) (fun bits=>bits=b::List.replicate k false)
      (3*(k+1)+4) (k+3) := by
  let input := bit b::unary (k+1)
  let out := b::List.replicate k false
  let T := Turing.Tape.mk₂ [.sep] (out.map bit++[.sep])
  let last : Cfg 8 × ℤ := (⟨8,T⟩,1)
  let beginRun : Cfg 8 × ℤ := (Turing.TM0.init input,0)
  have start : after booleanRecordMachine input 0=some beginRun := rfl
  have seg : Segment booleanRecordMachine 0 ((k:ℤ)+2) beginRun (3*(k+1)+4) last := by
    have exactRun := ssc_tm_boolean_record_write b k [] [] 0
    simpa [beginRun,last,input,out,T,Turing.TM0.init,Turing.Tape.mk₁,booleanRecordCfg,bit] using exactRun
  obtain ⟨endRun,visits⟩ := ssc_tm_segment input start seg
  refine ⟨⟨8,T⟩,1,0,(k:ℤ)+2,out,?_,?_,?_,rfl,le_rfl,?_,?_,?_⟩
  · simpa only [Nat.zero_add] using endRun
  · rfl
  · exact tapeWord out [.sep] []
  · dsimp [input,unary]
    simp
  · omega
  · intro j hj c p pos
    exact visits j hj (c,p) (by simpa using pos)
