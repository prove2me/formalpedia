-- Prove2me | Definitions.hex_0e.hex_f1.Def_SscVertexBits
-- name    : SscVertexBits
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:12.005753+00:00
-- url     : https://prove2.me/theorems/0ef19df3-4ea8-59d9-af5b-60f5d36b310c
-- title:
--   Reading argument and description bits
-- statement:
--   Counted and delimiter-free loops read every encoded bit into the selected word register.

import Definitions.hex_7f.hex_0b.Def_SscVertexRowProgram

namespace Ssc.D1.VertexProof

open Ssc.WordCode Ssc.D1.VertexProgram
open Ssc.WordCode.Block

private abbrev zbit := Block.push reverseBits false
private abbrev obit := Block.push reverseBits true
private abbrev capture := readPair input zbit obit
private abbrev takeWidth := times width capture
private abbrev takeRest := drainPairs input zbit obit

private theorem readOne (s : Store 20) (x : Bool) (xs : List Bool) (hx : s input=x::(!x)::xs) :
    capture.proc.result s=Function.update (Function.update s input xs) reverseBits (x::s reverseBits) ∧
      capture.proc.bound s=10 := by
  obtain ⟨a,c⟩ := pairRun input zbit obit s x (!x) xs hx
  have ne : reverseBits≠input := by decide
  cases x <;> simpa [capture,zbit,obit,Block.push,ne] using And.intro a c

theorem readCountBits (bits : List Bool) (rest : List Bool) (s : Store 20)
    (cnt : s width=List.replicate bits.length true) (src : s input=stream (bits.map bit) rest) :
    takeWidth.proc.result s input=rest ∧ takeWidth.proc.result s reverseBits=bits.reverse++s reverseBits ∧
      takeWidth.proc.bound s=15*bits.length+3 := by
  induction bits generalizing s with
  | nil =>
    have h := Proc.repeat_empty width capture.proc (capture.frame width (by decide)) s (by simpa using cnt)
    change takeWidth.proc.result s=s ∧ takeWidth.proc.bound s=3 at h
    simp [h.1,h.2,src,stream]
  | cons x xs ih =>
    let a := Function.update s width (List.replicate xs.length true)
    let t := capture.proc.result a
    have co : s width=true::List.replicate xs.length true := by simpa [List.replicate_succ] using cnt
    have h := Proc.repeat_step width capture.proc (capture.frame width (by decide)) s true _ co
    change takeWidth.proc.result s=takeWidth.proc.result t ∧ takeWidth.proc.bound s=capture.proc.bound a+5+takeWidth.proc.bound t at h
    have mark : a input=x::(!x)::stream (xs.map bit) rest := by
      rw [show a input=s input from Function.update_of_ne (by decide) _ _,src,List.map_cons,stream_bit]
    have rev : a reverseBits=s reverseBits := Function.update_of_ne (by decide) _ _
    obtain ⟨act,price⟩ := readOne a x _ mark
    change t=_ at act
    have tc : t width=List.replicate xs.length true := (capture.frame width (by decide) a).trans (by simp [a])
    have ti : t input=stream (xs.map bit) rest := by simp [act,show input≠reverseBits by decide]
    have tr : t reverseBits=x::s reverseBits := by simp [act,rev]
    obtain ⟨u,w,c⟩ := ih t tc ti
    simp only [h.1,h.2,u,w,c,price,tr,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    simp [Nat.mul_add] <;> omega

private theorem shortens (s : Store 20) (h : s input≠[]) : (capture.proc.result s input).length<(s input).length := by
  cases hw : s input with
  | nil => exact (h hw).elim
  | cons b xs =>
    have ne : input≠reverseBits := by decide
    cases b <;> simp [capture,readPair,Block.branch,Block.seq,Block.tail,zbit,obit,Block.push,Proc.choose,hw,ne]

private theorem drainEmpty (s : Store 20) (hw : s input=[]) :
    takeRest.proc.result s=s ∧ takeRest.proc.bound s=3 := Proc.while_empty input capture.proc (fun a => (a input).length) shortens s hw

private theorem drainStep (s : Store 20) (hw : s input≠[]) : takeRest.proc.result s=takeRest.proc.result (capture.proc.result s) ∧
    takeRest.proc.bound s=capture.proc.bound s+3+takeRest.proc.bound (capture.proc.result s) :=
  Proc.while_step input capture.proc (fun a => (a input).length) shortens s hw

theorem readAllBits (bits : List Bool) (s : Store 20) (src : s input=stream (bits.map bit) []) :
    takeRest.proc.result s reverseBits=bits.reverse++s reverseBits ∧ takeRest.proc.result s input=[] ∧
      takeRest.proc.bound s=13*bits.length+3 := by
  induction bits generalizing s with
  | nil =>
    have h := drainEmpty s (by simpa [stream] using src)
    simp [h.1,h.2,src,stream]
  | cons x xs ih =>
    rw [List.map_cons,stream_bit] at src
    let t := capture.proc.result s
    have run := drainStep s (by simp [src])
    have pair := readOne s x _ src
    change t=_ ∧ capture.proc.bound s=10 at pair
    have more : t input=stream (xs.map bit) [] := by simp [pair.1,show input≠reverseBits by decide]
    have r : t reverseBits=x::s reverseBits := by simp [pair.1]
    obtain ⟨w,i,c⟩ := ih t more
    change takeRest.proc.result s=takeRest.proc.result t ∧ takeRest.proc.bound s=capture.proc.bound s+3+takeRest.proc.bound t at run
    simp only [run.1,run.2,w,i,c,pair.2,r,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    simp [Nat.mul_add] <;> omega

theorem argsCorrect (s : Store 20) (args : List Bool) (src : s input=stream (args.map bit) []) :
    readArgs.proc.result s wires=args ∧ readArgs.proc.result s outBit=[args.getLast?.getD false] := by
  let a := (seq (Block.clear wires) (Block.clear reverseBits)).proc.result s
  let t := takeRest.proc.result a
  have ar : a reverseBits=[] := by simp [a,Block.seq,Block.clear]
  have aw : a wires=[] := by simp [a,Block.seq,Block.clear,show wires≠reverseBits by decide]
  have ai : a input=s input := (seq (Block.clear wires) (Block.clear reverseBits)).frame input (by decide) s
  have r : t reverseBits=args.reverse := by simpa [t,ar] using (readAllBits args a (ai.trans src)).1
  have tw : t wires=[] := (takeRest.frame wires (by decide) a).trans aw
  let b := (saveHead reverseBits outBit).proc.result t
  have br : b reverseBits=args.reverse := ((saveHead reverseBits outBit).frame reverseBits (by decide) t).trans r
  have bw : b wires=[] := ((saveHead reverseBits outBit).frame wires (by decide) t).trans tw
  have bv : b outBit=[args.getLast?.getD false] := by simp [b,(zeroHead reverseBits outBit t).1,r]
  change (moveRev reverseBits wires).proc.result b wires=args ∧ (moveRev reverseBits wires).proc.result b outBit=_
  constructor
  · simp [Block.moveRev,transfer,br,bw]
  · exact ((moveRev reverseBits wires).frame outBit (by decide) b).trans bv

theorem selectedPayload (s : Store 20) (bits rest : List Bool) (n : s width=List.replicate bits.length true)
    (input_ : s input=stream (bits.map bit) rest) :
    let body := series [Block.clear reverseBits,takeWidth,Block.clear description,moveRev reverseBits description]
    body.proc.result s description=bits := by
  let a := (Block.clear reverseBits).proc.result s
  let t := takeWidth.proc.result a
  have ac : a width=s width := (Block.clear reverseBits).frame width (by decide) s
  have ai : a input=s input := (Block.clear reverseBits).frame input (by decide) s
  have ar : a reverseBits=[] := by simp [a,Block.clear]
  have tr : t reverseBits=bits.reverse := by
    simpa [ar,t] using (readCountBits bits rest a (ac.trans n) (ai.trans input_)).2.1
  let b := (Block.clear description).proc.result t
  have br : b reverseBits=bits.reverse := ((Block.clear description).frame reverseBits (by decide) t).trans tr
  have bd : b description=[] := by simp [b,Block.clear]
  change (moveRev reverseBits description).proc.result b description=bits
  simp [Block.moveRev,transfer,br,bd]

end Ssc.D1.VertexProof


