-- Prove2me | Definitions.hex_e4.hex_48.Def_SscRootOutput
-- name    : SscRootOutput
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:46.911754+00:00
-- url     : https://prove2.me/theorems/e44853cb-a764-5f89-b48c-0c8d7d8e8cbd
-- title:
--   Writing the original coefficients
-- statement:
--   A reusable word program extracts each constant inner coordinate of a dense tower block in input coefficient order and precision.

import Definitions.hex_f6.hex_4a.Def_SscFieldRepack
import Definitions.hex_de.hex_1b.Def_SscHornerWords
import Definitions.hex_cb.hex_4c.Def_SscPacketCodec

namespace Ssc.D1.RootOutput

open WordCode WordCode.Block WordCode.Resources Pointwise

def bits {d k p} (a : SampleBlock d k p) := (List.finRange (k+1)).flatMap (fun j => (TapeCodec.residue p).write ((a.get j).get 0))

theorem first {A d w} (enc : A→List Bool) (size : ∀x,(enc x).length=w) (v : Vector A (d+1)) :
    WordChunk.padded w (words enc v)=enc (v.get 0) := by
  have as : v=Vector.ofFn (fun i : Fin (d+1)=>v.get i) := by
    change v=Vector.ofFn (fun i : Fin (d+1)=>v[i.val]); rw [Vector.ofFn_getElem]
  conv_lhs => rw [as,HornerWords.ofFnWords,List.ofFn_succ,List.flatMap_cons]
  rw [←size (v.get 0),WordChunk.readPrefix]

theorem single (x : List Bool) : WordChunk.padded x.length x=x := by
  simpa only [List.append_nil] using WordChunk.readPrefix x []

/-- Read the constant inner coordinate of each outer coefficient in its original bit order. -/
theorem extract {d k p} (a : SampleBlock d k p) (s : Store 11) (tail : List Bool)
    (raw : s 0=(TapeCodec.block d k p).write a++tail) (width : (s 1).length=(d+1)*p)
    (prec : (s 2).length=p) (target : (s 3).length=p) (order : (s 4).length=k+1) :
    Repack.program.proc.result s 0=tail ∧ Repack.program.proc.result s 5=bits a := by
  let enc := (TapeCodec.residue p).write
  let xs := (List.finRange (k+1)).map (fun i=>words enc (a.get i))
  have size (x : ZMod (2^p)) : (enc x).length=p := by simp [enc,TapeCodec.residue]
  have unpacked : s 0=xs.flatten++tail := by
    rw [raw]; congr 1
    change words (words enc) a=_
    rw [wordList]; rfl
  have count : (s 4).length=xs.length := by simp [xs,order]
  have fixed (x) (h : x∈xs) : x.length=(s 1).length := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [width,Pointwise.length enc size]
  obtain ⟨next,output⟩ := Repack.run xs tail s unpacked count fixed
  refine ⟨next,output.trans ?_⟩
  simp only [xs,List.flatMap_map,bits,Function.comp_apply]
  apply List.flatMap_congr
  intro i _
  change Repack.recode (s 2).length (s 3).length (words enc (a.get i))=enc ((a.get i).get 0)
  rw [Repack.recode,prec,target,first enc size]
  simpa only [size] using single (enc ((a.get i).get 0))

end Ssc.D1.RootOutput


