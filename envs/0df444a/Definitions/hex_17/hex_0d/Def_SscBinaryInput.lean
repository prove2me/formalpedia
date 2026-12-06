-- Prove2me | Definitions.hex_17.hex_0d.Def_SscBinaryInput
-- name    : SscBinaryInput
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:58.67873+00:00
-- url     : https://prove2.me/theorems/170d8c11-9f90-541e-b7f5-b7f8c3d84e46
-- title:
--   Parsing a binary tape word
-- statement:
--   Recovers each binary input digit from its two-symbol representation in the stack compiler.

import Definitions.hex_f6.hex_4a.Def_SscFieldRepack
import Definitions.hex_10.hex_15.Def_SscWordProcedureInit
import Definitions.hex_e4.hex_b7.Def_SscModeWidth
import Definitions.hex_69.hex_63.Def_SscTensor

namespace Ssc.WordCode.BinaryInput

open WordProcedure Resources

def half : Operation 4 1 where
  input := Fin.castAddEmb 3
  output := 0
  body := ModeWidth.half
  eval s := List.replicate ((s 0).length/2) true
  polynomial := ModeWidth.halfPoly
  correct s := (ModeWidth.halfRun s).1

def setup : WordProcedure.Command 11 4 := WordProcedure.sequence [
  call half 4 ![0],bitAt 1 true,pushAt 1 true,bitAt 2 true,bitAt 3 true]
def program := setup.thenDo (WordProcedure.Command.onVisible Repack.program Repack.polynomial)
def decode := exportWord (n:=1) (t:=10) program 5

def pairs (x : List Bool) := (x.map Ssc.bit).flatMap symbolBits
private theorem size (b : Bool) : (symbolBits (Ssc.bit b)).length=2 := by cases b <;> rfl

theorem pairsSize (x : List Bool) : (pairs x).length=2*x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    change (symbolBits (Ssc.bit b)++pairs xs).length=2*(xs.length+1)
    rw [List.length_append,size,ih]; omega

private theorem firstBits (x : List Bool) : (x.map (fun b=>symbolBits (Ssc.bit b))).flatMap (Repack.recode 1 1)=x := by
  induction x with
  | nil => rfl
  | cons b xs ih => simp only [List.map_cons,List.flatMap_cons,ih]; cases b <;> rfl

theorem decoded (x : List Bool) : decode.eval ![pairs x]=x := by
  let s := initial 10 (![pairs x] : Store 1)
  let a := setup.eval s
  let cells := x.map (fun b=>symbolBits (Ssc.bit b))
  have raw : s 0=pairs x := rfl
  have same : a 0=pairs x := by simp (disch := decide) [a,setup,Function.update_of_ne,raw]
  have count : (s 0).length=2*x.length := (congrArg List.length raw).trans (pairsSize x)
  have clock : (a 4).length=cells.length := by
    simp (disch := decide) [a,setup,half,count,cells,Function.update_of_ne]
  have orig : (a 1).length=2 := by simp (disch := decide) [a,setup,Function.update_of_ne]
  have lo : (a 2).length=1 := by simp (disch := decide) [a,setup,Function.update_of_ne]
  have hi : (a 3).length=1 := by simp (disch := decide) [a,setup,Function.update_of_ne]
  have data : a 0=cells.flatten++[] := by rw [same,List.append_nil]; simp [pairs,cells,List.flatMap_def,List.map_map,Function.comp_def]
  have sz (w) (h : w∈cells) : w.length=(a 1).length := by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h; exact (size b).trans orig.symm
  have ans := (Repack.run cells [] a data clock sz).2
  change Repack.program.proc.result a 5=_
  rw [ans,lo,hi]
  exact firstBits x

end Ssc.WordCode.BinaryInput


