-- Prove2me | Definitions.hex_de.hex_1b.Def_SscHornerWords
-- name    : SscHornerWords
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:16.297779+00:00
-- url     : https://prove2.me/theorems/de1bf619-c9f6-542c-9fd5-ec6774ce6100
-- title:
--   Word identities for polynomial multiplication
-- statement:
--   Reading a reversed field locates the last coefficient. Prepending a zero field and truncating implements the shift of polynomial coefficients.

import Definitions.hex_cf.hex_8f.Def_SscPointwise
import Definitions.hex_b3.hex_fc.Def_SscBinaryWord
import Mathlib.Data.List.OfFn

namespace Ssc.D1.HornerWords

open WordCode.BinaryWord Pointwise

def initCoeffs {A d} (v : Vector A (d+1)) : Vector A d := Vector.ofFn (fun i=>v.get i.castSucc)

def shifted {A d} (zero : A) (v : Vector A (d+1)) : Vector A (d+1) :=
  Vector.ofFn (Fin.cases zero (fun i=>v.get i.castSucc))

theorem ofFnWords {A n} (enc : A→List Bool) (f : Fin n→A) :
    words enc (Vector.ofFn f)=(List.ofFn f).flatMap enc := by simp only [words,Vector.toList_ofFn]

theorem unpack {A d} (enc : A→List Bool) (v : Vector A (d+1)) :
    words enc v=words enc (initCoeffs v)++enc (v.get (Fin.last d)) := by
  have eq : v=Vector.ofFn (fun i : Fin (d+1)=>v.get i) := by
    change v=Vector.ofFn (fun i : Fin (d+1)=>v[i.val]); rw [Vector.ofFn_getElem]
  conv_lhs => rw [eq,ofFnWords,List.ofFn_succ']
  simp only [initCoeffs,ofFnWords,List.concat_eq_append,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem shiftWords {A d} (enc : A→List Bool) (zero : A) (v : Vector A (d+1)) :
    words enc (shifted zero v)=enc zero++words enc (initCoeffs v) := by
  simp [shifted,initCoeffs,ofFnWords,List.ofFn_succ]

theorem lastWord {A d w} (enc : A→List Bool) (fixed : ∀ a,(enc a).length=w) (v : Vector A (d+1)) :
    (WordChunk.padded w (words enc v).reverse).reverse=enc (v.get (Fin.last d)) := by
  let last := enc (v.get (Fin.last d))
  have size : last.reverse.length=w := by simp [last,fixed]
  rw [unpack enc v,List.reverse_append,←size,WordChunk.readPrefix,List.reverse_reverse]

theorem shiftWord {A d w} (enc : A→List Bool) (fixed : ∀ a,(enc a).length=w) (z : A) (v : Vector A (d+1)) :
    WordChunk.padded ((d+1)*w) (enc z++words enc v)=words enc (shifted z v) := by
  have l := Pointwise.length enc fixed (shifted z v)
  rw [unpack enc v,←List.append_assoc,←shiftWords,←l,WordChunk.readPrefix]

theorem constWord {A n} (enc : A→List Bool) (z : A) :
    copies (enc z) n=words enc (Vector.replicate n z) := by
  change copies (enc z) n=(Vector.replicate n z).toList.flatMap enc
  simp only [Vector.toList_replicate]
  induction n with
  | zero => rfl
  | succ n h => simp [copies_succ,h,List.replicate_succ]

theorem reverseFields {A} (enc : A→List Bool) (xs : List A) :
    (xs.flatMap enc).reverse=xs.reverse.flatMap (fun x=>(enc x).reverse) := by
  induction xs <;> simp_all

theorem ofFnGet {A n} (f : Fin n→A) (i : Fin n) : (Vector.ofFn f).get i=f i := by
  change (Vector.ofFn f)[i.val]=_; simp

theorem replicateGet {A n} (x : A) (i : Fin n) : (Vector.replicate n x).get i=x := by
  change (Vector.replicate n x)[i.val]=_; simp

def next {A d} (ops : RingCode A) (low x : Vector A (d+1)) (b : A) (acc : Vector A (d+1)) : Vector A (d+1) :=
  Vector.ofFn (fun i=>ops.add (ops.mul b (x.get i)) ((ops.shift low acc).get i))

theorem nextFormula {A d} (ops : RingCode A) (low x : Vector A (d+1)) (b : A) (acc : Vector A (d+1)) :
    arrayOp ops.add (arrayOp ops.mul (Vector.replicate _ b) x)
      (arrayOp ops.sub (shifted ops.zero acc)
        (arrayOp ops.mul (Vector.replicate _ (acc.get (Fin.last d))) low))=next ops low x b acc := by
  simp only [next,arrayOp,RingCode.shift,shifted,ofFnGet,replicateGet]

end Ssc.D1.HornerWords


