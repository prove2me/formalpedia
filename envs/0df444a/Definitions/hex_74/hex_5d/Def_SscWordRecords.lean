-- Prove2me | Definitions.hex_74.hex_5d.Def_SscWordRecords
-- name    : SscWordRecords
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:40.824841+00:00
-- url     : https://prove2.me/theorems/745da106-963c-5142-af98-ce434cbbebda
-- title:
--   Length-prefixed records
-- statement:
--   Polynomial-time routines write, skip and read an indexed variable-length word on the work tape, with a proof that the suffix is preserved.

import Definitions.hex_10.hex_15.Def_SscWordProcedureInit
import Definitions.hex_1f.hex_14.Def_SscParsingPrimitives

namespace Ssc.WordCode.WordRecords

open WordProcedure Resources

def framed (x tail : List Bool) := List.replicate x.length true++false::(x++tail)
def stream (xs : List (List Bool)) (tail : List Bool) := xs.foldr framed tail

def start (raw : List Bool) := WordChunk.padded (PackedNat.split raw).1 (PackedNat.split raw).2
def rest (raw : List Bool) := (PackedNat.split raw).2.drop (PackedNat.split raw).1

theorem split (x tail : List Bool) : start (framed x tail)=x ∧ rest (framed x tail)=tail := by
  simp [start,rest,framed,PackedNat.splitCode,WordChunk.readPrefix,List.drop_append_length]

theorem shrinks (raw : List Bool) : (rest raw).length≤raw.length := by
  simp only [rest,List.length_drop]; have h := (PackedNat.size raw).2; omega

def readCode (p : BinaryWord.Primitive) : WordProcedure.Command 3 5 := WordProcedure.sequence [
  call (binary BinaryWord.unaryValue) 1 ![0,0],call (binary BinaryWord.unaryRest) 2 ![0,0],
  call (binary p) 2 ![2,1]]

private theorem readValue (p : BinaryWord.Primitive) (s : Store 3) :
    (readCode p).eval s 2=p.eval (PackedNat.split (s 0)).2 (List.replicate (PackedNat.split (s 0)).1 true) := by
  simp (disch := decide) [readCode,binary,BinaryWord.unaryValue,BinaryWord.unaryRest,Function.update_of_ne]

def headOp : Operation 8 1 := operation (readCode BinaryWord.take) (Fin.castAddEmb 2) 2 (fun a=>start (a 0)) (by
  intro s; rw [readValue]; simp [BinaryWord.take,start] <;> rfl)

def restOp : Operation 8 1 := operation (readCode BinaryWord.drop) (Fin.castAddEmb 2) 2 (fun a=>rest (a 0)) (by
  intro s; rw [readValue]; simp [BinaryWord.drop,rest] <;> rfl)

def advance : WordProcedure.Command 2 8 := call restOp 0 ![0]

def skip := counted 1 advance (fun s=>by simp [advance]) 0 (by
  intro B s big fits i
  fin_cases i
  · exact (shrinks (s 0)).trans (fits 0)
  · exact fits 1)

def skipWords : ℕ→List Bool→List Bool
  | 0,raw => raw
  | n+1,raw => skipWords n (rest raw)

private theorem loopValue (fuel : List Bool) (s : Store 2) :
    iterate 1 advance.eval fuel s 0=skipWords fuel.length (s 0) := by
  induction fuel generalizing s with
  | nil => rfl
  | cons b bs ih =>
    change iterate 1 advance.eval bs (advance.eval (Function.update s (1:Fin 2) bs)) 0=_
    rw [ih]; rfl

def skipOp : Operation 10 2 := operation skip (Function.Embedding.refl (Fin 2)) 0
  (fun a=>skipWords (a 1).length (a 0)) (fun s=>loopValue (s 1) s)

def getCode : WordProcedure.Command 3 10 := WordProcedure.sequence [call skipOp 2 ![0,1],call (headOp.place (Fin.castAddEmb 2)) 2 ![2]]
def get : Operation 13 2 := operation getCode (Fin.castAddEmb 1) 2
  (fun a=>start (skipWords (a 1).length (a 0))) (fun _=>rfl)

def packCode : WordProcedure.Command 3 5 := WordProcedure.sequence [
  bitAt 1 true,call (binary BinaryWord.broadcast) 2 ![1,0],bitAt 1 false,appendTo 2 1,appendTo 2 0]

private theorem ones (n : ℕ) : BinaryWord.copies [true] n=List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [BinaryWord.copies_succ,ih,List.replicate_succ]

def packOp : Operation 8 1 := operation packCode (Fin.castAddEmb 2) 2 (fun a=>framed (a 0) []) (by
  intro s
  simp (disch := decide) [packCode,binary,BinaryWord.broadcast,ones,framed,List.append_assoc,Function.update_of_ne] <;> rfl)

theorem afterPrefix (pre suffix : List (List Bool)) (tail : List Bool) :
    skipWords pre.length (stream (pre++suffix) tail)=stream suffix tail := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    change skipWords xs.length (rest (framed x (stream (xs++suffix) tail)))=_
    rw [(split ..).2,ih]

theorem lookup (pre suffix : List (List Bool)) (x tail clock : List Bool) (stepCount : clock.length=pre.length) :
    get.eval ![stream (pre++x::suffix) tail,clock]=x := by
  change start (skipWords clock.length (stream (pre++x::suffix) tail))=_
  rw [stepCount,afterPrefix]
  exact (split x (stream suffix tail)).1

end Ssc.WordCode.WordRecords


