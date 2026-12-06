-- Prove2me | Definitions.hex_5d.hex_45.Def_SscOriginalRows
-- name    : SscOriginalRows
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:02:39.325892+00:00
-- url     : https://prove2.me/theorems/5d458a5c-dcf1-57ad-bf51-b9891e8b4c1b
-- title:
--   Original vertex records
-- statement:
--   The original graph serializer and the port reader agree on both the encoded row and its following input cursor, including description bits.

import Definitions.hex_8f.hex_5b.Def_SscOriginalPorts

namespace Ssc.D1.OriginalRows

open WordCode WordCode.WordProcedure

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

abbrev Descriptor := List ℕ×List Bool

def bits (desc : List Bool) := (desc.map bit).flatMap symbolBits
def raw (v : Descriptor) (tail : List Bool) := UnaryReader.encoded v.1.length
  (OriginalPorts.external v.1 (UnaryReader.encoded v.2.length (bits v.2++tail)))
def stream (vs : List Descriptor) (tail : List Bool) := vs.foldr raw tail
def ports (v : Descriptor) := TapeCodec.natural.write v.1.length++OriginalPorts.packed v.1
def row (side : Bool) (i : ℕ) (v : Descriptor) := ports v++([false,side]++TapeCodec.natural.write i)

def rows (side : Bool) : ℕ→List Descriptor→List Bool
  | _,[] => []
  | i,v::vs => row side i v++rows side (i+1) vs

theorem bitsLength (desc : List Bool) : (bits desc).length=2*desc.length := by
  induction desc with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [bits,bit,symbolBits] at ih ⊢ <;> omega

theorem extra (ns : List ℕ) (tail : List Bool) :
    (OriginalPorts.packed ns).length+tail.length≤(OriginalPorts.external ns tail).length := by
  induction ns with
  | nil => simp [OriginalPorts.packed,OriginalPorts.external]
  | cons n ns ih =>
    change (TapeCodec.natural.write n++OriginalPorts.packed ns).length+tail.length≤
      (UnaryReader.encoded n (OriginalPorts.external ns tail)).length
    rw [List.length_append,TapeCodec.natural_size,OriginalPorts.fieldLength]; omega

theorem rowRoom (v : Descriptor) (tail : List Bool) : (ports v).length+tail.length≤(raw v tail).length := by
  have smaller := extra v.1 (UnaryReader.encoded v.2.length (bits v.2++tail))
  rw [OriginalPorts.fieldLength,List.length_append] at smaller
  rw [ports,List.length_append,TapeCodec.natural_size,raw,OriginalPorts.fieldLength]
  omega

theorem sizeBound (side : Bool) (i : ℕ) (vs : List Descriptor) (tail : List Bool) :
    (rows side i vs).length≤(stream vs tail).length+vs.length*(i+vs.length+3) := by
  induction vs generalizing i with
  | nil => simp [rows]
  | cons v vs ih =>
    have h := ih (i+1)
    have fit := rowRoom v (stream vs tail)
    change (row side i v++rows side (i+1) vs).length≤(raw v (stream vs tail)).length+(vs.length+1)*(i+(vs.length+1)+3)
    simp only [row,List.length_append,List.length_cons,List.length_nil,TapeCodec.natural_size]
    nlinarith only [h,fit]

theorem portValues (v : Descriptor) (tail : List Bool) :
    OriginalPorts.data.eval ![raw v tail]=ports v ∧ OriginalPorts.remainder.eval ![raw v tail]=UnaryReader.encoded v.2.length (bits v.2++tail) := by
  let t : Store 6 := initial 5 (![raw v tail] : Store 1)
  have a : t 0=raw v tail := rfl
  have h := OriginalPorts.run v.1 (UnaryReader.encoded v.2.length (bits v.2++tail)) t a
  exact ⟨h.2,h.1⟩

attribute [local irreducible] OriginalPorts.data OriginalPorts.remainder

def skipHeader := ExternalFields.restOp.place (Fin.castAddEmb 12)
def readHeader := ExternalFields.valueOp.place (Fin.castAddEmb 12)
def dropBits := (binary BinaryWord.drop).place (Fin.castAddEmb 10)

def skip : WordProcedure.Command 3 15 := sequence [
  call (unaryOp OriginalPorts.remainder) 1 ![0],call readHeader 2 ![1],call skipHeader 1 ![1],appendTo 2 2,
  call dropBits 0 ![1,2]]

def skipRow := exportWord (n:=1) (t:=2) skip 0

private theorem afterSkip (s : Store 3) : skip.eval s 0=
    (ExternalFields.rest (OriginalPorts.remainder.eval ![s 0])).drop
      (2*(ExternalFields.number (OriginalPorts.remainder.eval ![s 0])).length) := by
  simp (disch := decide) [skip,unaryOp,skipHeader,readHeader,dropBits,Operation.place,ExternalFields.restOp,ExternalFields.valueOp,
    binary,BinaryWord.drop,Function.update_of_ne,two_mul]

theorem skipped (v : Descriptor) (tail : List Bool) : skipRow.eval ![raw v tail]=tail := by
  let t : Store 3 := initial 2 (![raw v tail] : Store 1)
  have p := (portValues v tail).2
  have r := ExternalFields.split v.2.length (bits v.2++tail)
  change skip.eval t 0=tail
  rw [afterSkip]
  change (ExternalFields.rest (OriginalPorts.remainder.eval ![raw v tail])).drop (2*(ExternalFields.number (OriginalPorts.remainder.eval ![raw v tail])).length)=tail
  rw [p,r.1,r.2,List.length_replicate,←bitsLength,List.drop_append_length]

theorem symbolPorts {n} (ps : List (Fin n)) (tail : List Bool) :
    (ps.flatMap (fun i=>Ssc.unary i.val)).flatMap symbolBits++tail=OriginalPorts.external (ps.map Fin.val) tail := by
  induction ps with
  | nil => rfl
  | cons i ps ih =>
    change (Ssc.unary i.val++ps.flatMap _).flatMap symbolBits++tail=UnaryReader.encoded i.val _
    rw [List.flatMap_append,List.append_assoc,ih]; rfl

private theorem externalAppend (ns : List ℕ) (a b : List Bool) :
    OriginalPorts.external ns a++b=OriginalPorts.external ns (a++b) := by
  induction ns with
  | nil => rfl
  | cons i ns ih =>
    change (UnaryReader.encoded i (OriginalPorts.external ns a))++b=UnaryReader.encoded i (OriginalPorts.external ns (a++b))
    simp only [UnaryReader.encoded,List.append_assoc,ih]

theorem fromOriginal {n} (ps : List (Fin n)) (desc tail : List Bool) :
    (encodeTensorVertex ps desc).flatMap symbolBits++tail=raw (ps.map Fin.val,desc) tail := by
  simp only [encodeTensorVertex,List.flatMap_append,List.append_assoc,raw,List.length_map,UnaryReader.encoded,bits,symbolPorts,externalAppend]

end Ssc.D1.OriginalRows


