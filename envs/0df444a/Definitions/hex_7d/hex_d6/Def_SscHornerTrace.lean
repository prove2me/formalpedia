-- Prove2me | Definitions.hex_7d.hex_d6.Def_SscHornerTrace
-- name    : SscHornerTrace
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:29.577934+00:00
-- url     : https://prove2.me/theorems/7dd66903-43cf-5508-aa48-553f8709a66c
-- title:
--   The Horner multiplication step
-- statement:
--   The actual instruction sequence multiplies the current value by the quotient generator, subtracts the monic overflow, and adds the next digit times the multiplicand.

import Definitions.hex_94.hex_b2.Def_SscHornerProgram
import Definitions.hex_de.hex_1b.Def_SscHornerWords

namespace Ssc.D1.HornerTrace

open WordCode WordCode.BinaryWord WordRing WordPlan Pointwise HornerWords HornerProgram

def Reaches {A} (ops : RingCode A) (enc : A→List Bool) (s : View) (cs : List Cmd) (post : View→Prop) :=
  ∃ t, Trace ops enc s cs t ∧ post t

theorem bits {A} {ops : RingCode A} {enc : A→List Bool} {s z l r b cs post} (w : List Bool)
    (eq : BinaryWord.Primitive.eval b (s l) (s r)=w) (later : Reaches ops enc (Function.update s z w) cs post) :
    Reaches ops enc s (.bits b z l r :: cs) post := by
  subst w
  obtain ⟨t,tr,ht⟩ := later
  exact ⟨t,.cons (.bits ..) tr,ht⟩

theorem ringOp {A} {ops : RingCode A} {enc : A→List Bool} {s z l r op cs post} (a b : A)
    (left : s l=enc a) (right : s r=enc b)
    (later : Reaches ops enc (Function.update s z (enc (act ops op a b))) cs post) :
    Reaches ops enc s (.ring op z l r :: cs) post := by
  obtain ⟨t,tr,ht⟩ := later
  exact ⟨t,.cons (.ring a b _ _ _ _ left right) tr,ht⟩

theorem stop {A} {ops : RingCode A} {enc : A→List Bool} {s post} (done_ : post s) :
    Reaches ops enc s [] post := ⟨_,.nil _,done_⟩

theorem nextTrace {A d w} (ops : RingCode A) (enc : A→List Bool) (fixed : ∀ a,(enc a).length=w)
    (zero : enc ops.zero=List.replicate w false) (low x acc : Vector A (d+1)) (b : A)
    (rest : List Bool) (s : View) (arg : s 0=words enc x) (width : (s 3).length=w)
    (num : (s 4).length=d+1) (modulus : s 5=words enc low) (current : s 6=words enc acc)
    (digits : s 7=(enc b).reverse++rest) :
    Reaches (algebra ops (d+1)) (words enc) s nextCommands
      (fun t=>t 17=words enc (next ops low x b acc)) := by
  let m := d+1
  let top := acc.get (Fin.last d)
  let over := arrayOp ops.mul (Vector.replicate m top) low
  let shift := arrayOp ops.sub (shifted ops.zero acc) over
  let term := arrayOp ops.mul (Vector.replicate m b) x
  have val (a : A) : (enc a).reverse.length=w := by simp [fixed]
  unfold nextCommands
  refine bits (enc b).reverse ?_ ?_
  · change WordChunk.padded (s 3).length (s 7)=_
    rw [width,digits,←val b,WordChunk.readPrefix]
  refine bits (enc b) ?_ ?_
  · simp (disch := decide) [rev,Function.update_of_ne]
  refine bits (words enc acc).reverse ?_ ?_
  · simp (disch := decide) [rev,Function.update_of_ne,current]
  refine bits ((enc top).reverse) ?_ ?_
  · simp only [take,Function.update_self]
    simp (disch := decide) only [Function.update_of_ne,width]
    exact List.reverse_inj.mp (by simpa only [List.reverse_reverse] using lastWord enc fixed acc)
  refine bits (enc top) ?_ ?_
  · simp (disch := decide) [rev,Function.update_of_ne]
  refine bits (words enc (Vector.replicate m top)) ?_ ?_
  · simp (disch := decide) only [broadcast,Function.update_self,Function.update_of_ne,num]
    exact constWord enc top
  refine ringOp (Vector.replicate m top) low ?_ ?_ ?_
  · simp
  · simp (disch := decide) [Function.update_of_ne,modulus]
  refine bits (enc ops.zero) ?_ ?_
  · simp (disch := decide) only [zeros,Function.update_self,Function.update_of_ne,width,zero]
  refine bits (enc ops.zero++words enc acc) ?_ ?_
  · simp (disch := decide) only [cat,Function.update_self,Function.update_of_ne,current]
  refine bits (words enc (shifted ops.zero acc)) ?_ ?_
  · simp (disch := decide) only [take,Function.update_self,Function.update_of_ne,arg,Pointwise.length enc fixed]
    exact shiftWord enc fixed ops.zero acc
  refine ringOp (shifted ops.zero acc) over ?_ ?_ ?_
  · simp
  · simp (disch := decide) only [Function.update_self,Function.update_of_ne]
    rfl
  refine bits (words enc (Vector.replicate m b)) ?_ ?_
  · simp (disch := decide) only [broadcast,Function.update_self,Function.update_of_ne,num]
    exact constWord enc b
  refine ringOp (Vector.replicate m b) x ?_ ?_ ?_
  · simp
  · simp (disch := decide) [Function.update_of_ne,arg]
  refine ringOp term shift ?_ ?_ ?_
  · rfl
  · simp (disch := decide) only [Function.update_self,Function.update_of_ne]
    rfl
  apply stop
  simp only [Function.update_self]
  exact congrArg (words enc) (nextFormula ops low x b acc)

end Ssc.D1.HornerTrace


