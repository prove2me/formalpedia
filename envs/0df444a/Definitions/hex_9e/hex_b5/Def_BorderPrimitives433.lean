-- Prove2me | Definitions.hex_9e.hex_b5.Def_BorderPrimitives433
-- name    : BorderPrimitives433
-- status  : Definition
-- author  : @plainreed
-- created : 2026-12-08T16:21:48.904886+00:00
-- url     : https://prove2.me/theorems/9eb5873a-276e-5f14-8f7b-a1a054e1b929
-- title:
--   Private stack operations and measured computations
-- statement:
--   These definitions encode finite stack operations and record the work of elementary list and arithmetic procedures. The accompanying structural results relate the cost of reversing and measuring lists and converting unary inputs to their encoding lengths. Adapted from OpenAI's Lean development under Apache 2.0 for the field-general stretch theorem.
-- source:
--   https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/BorderVNP/CellCQFMeasured.lean

import Mathlib
import Definitions.hex_e4.hex_fa.Def_BorderMachine433D01
import Definitions.hex_a9.hex_2e.Def_BorderSite433
import Definitions.hex_ff.hex_b6.Def_BorderStretchReader433
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
-- OAI.Computability.QuantumFactoring.BitStackAdder
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram

/-- Literal full-adder truth tables, not an arithmetic oracle. -/
def sumBit (a b c : Bool) : Bool := xor a (xor b c)
def carryBit (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

lemma sum_carry (a b c : Bool) :
    a.toNat+b.toNat+c.toNat=(sumBit a b c).toNat+2*(carryBit a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

abbrev AddState := List Bool × List Bool × Bool × List Bool
abbrev addStateCode : AddState→List Bool :=
  prodCode id (prodCode id (prodCode Procedure.boolCode id))

def addStep (s : AddState) : AddState :=
  (s.1.tail,s.2.1.tail,
    carryBit (s.1.headD false) (s.2.1.headD false) s.2.2.1,
    sumBit (s.1.headD false) (s.2.1.headD false) s.2.2.1 :: s.2.2.2)

def addMeasure (s : AddState) : ℕ := s.1.length+s.2.1.length+s.2.2.1.toNat

def residual (s : AddState) : ℕ := binaryValue s.1+binaryValue s.2.1+s.2.2.1.toNat

def addInvariant (s : AddState) : ℕ :=
  binaryValue s.2.2.2.reverse+2^s.2.2.2.length*residual s

lemma binaryValue_head_tail (xs : List Bool) :
    binaryValue xs=(xs.headD false).toNat+2*binaryValue xs.tail := by
  cases xs <;> rfl

lemma addInvariant_step (s : AddState) : addInvariant (addStep s)=addInvariant s := by
  have hx:=binaryValue_head_tail s.1
  have hy:=binaryValue_head_tail s.2.1
  have hh:=sum_carry (s.1.headD false) (s.2.1.headD false) s.2.2.1
  simp only [addInvariant,addStep,List.reverse_cons,binaryValue_append,List.length_reverse,
    binaryValue,List.length_cons,pow_succ,residual]
  rw [hx,hy]
  nlinarith [congrArg (fun n : ℕ=>2^s.2.2.2.length*n) hh]

lemma addMeasure_step (s : AddState) : addMeasure (addStep s)≤addMeasure s-1 := by
  rcases s with ⟨xs,ys,c,zs⟩
  cases xs with
  | nil=>cases ys with
    | nil=>cases c <;> simp [addMeasure,addStep,carryBit]
    | cons b bs=>cases b <;> cases c <;> simp [addMeasure,addStep,carryBit]
  | cons a as=>cases ys with
    | nil=>cases a <;> cases c <;> simp [addMeasure,addStep,carryBit]
    | cons b bs=>cases a <;> cases b <;> cases c <;>
        simp [addMeasure,addStep,carryBit] <;> omega

lemma addMeasure_iterate (i : ℕ) (s : AddState) :
    addMeasure (addStep^[i] s)≤addMeasure s-i := by
  induction i with
  | zero=>simp
  | succ i ih=>
    rw [Function.iterate_succ_apply']
    exact (addMeasure_step _).trans (by omega)

lemma addInvariant_iterate (i : ℕ) (s : AddState) :
    addInvariant (addStep^[i] s)=addInvariant s := by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [Function.iterate_succ_apply',addInvariant_step,ih]

lemma residual_zero {s : AddState} (h : addMeasure s=0) : residual s=0 := by
  have hx : s.1=[]:=List.length_eq_zero_iff.mp (by unfold addMeasure at h;omega)
  have hy : s.2.1=[]:=List.length_eq_zero_iff.mp (by unfold addMeasure at h;omega)
  have hc : s.2.2.1.toNat=0:=by unfold addMeasure at h;omega
  simp [residual,hx,hy,hc,binaryValue]

def wordAdd (x : List Bool×List Bool) : List Bool :=
  (addStep^[x.1.length+x.2.length+1] (x.1,x.2,false,[])).2.2.2.reverse

lemma wordAdd_value (x : List Bool×List Bool) :
    binaryValue (wordAdd x)=binaryValue x.1+binaryValue x.2 := by
  let s : AddState:=(x.1,x.2,false,[])
  let i:=x.1.length+x.2.length+1
  have hz : addMeasure (addStep^[i] s)=0:=by
    have hh:=addMeasure_iterate i s
    simp only [s,i,addMeasure,Bool.toNat_false,Nat.add_zero] at hh
    dsimp only [s,i,addMeasure]
    omega
  have hh:=addInvariant_iterate i s
  simp only [addInvariant,residual_zero hz,Nat.mul_zero,Nat.add_zero] at hh
  simpa [s,i,wordAdd,residual,binaryValue] using hh

lemma addStep_size (s : AddState) :
    (addStateCode (addStep s)).length≤(addStateCode s).length+1 := by
  simp only [addStateCode,addStep,prodCode,pairBits_length,id_eq,Procedure.boolCode,
    List.length_cons,List.length_tail]
  omega

namespace Procedure
variable {α : Type} {ea : α→List Bool} {f : α→α}

noncomputable def iterateLinear (p : Procedure ea ea f) (c : ℕ)
    (hg : ∀a,(ea (f a)).length≤(ea a).length+c) :
    Procedure (prodCode unaryCode ea) ea (fun x=>f^[x.1] x.2) := by
  have hh : ∀ i a,(ea (f^[i] a)).length≤(ea a).length+i*c:=by
    intro i a
    induction i with
    | zero=>simp
    | succ i ih=>
      rw [Function.iterate_succ_apply']
      have h:=hg (f^[i] a)
      nlinarith
  exact p.iterate (Polynomial.C (c+1)*Polynomial.X) (by
    intro n a i hi
    have h:=hh i a
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    nlinarith)

noncomputable def addStepP : Procedure addStateCode addStateCode addStep := by
  let x:=first (id : List Bool→List Bool) (prodCode id (prodCode boolCode id))
  let rem:=second (id : List Bool→List Bool) (prodCode id (prodCode boolCode id))
  let y:=(first (id : List Bool→List Bool) (prodCode boolCode id)).comp rem
  let co:=(second (id : List Bool→List Bool) (prodCode boolCode id)).comp rem
  let c:=(first boolCode (id : List Bool→List Bool)).comp co
  let zs:=(second boolCode (id : List Bool→List Bool)).comp co
  let bits:=(head.comp x).pair ((head.comp y).pair c)
  let newc:=(ofBool₃ boolCode carryBit).comp bits
  let newb:=(ofBool₃ boolCode sumBit).comp bits
  exact ((tail.comp x).pair ((tail.comp y).pair
    (newc.pair (cons.comp (newb.pair zs))))).congrFun (by intro s;rfl)

noncomputable def wordAddP : Procedure (prodCode (id : List Bool→List Bool) id) id wordAdd := by
  let x:=first (id : List Bool→List Bool) (id : List Bool→List Bool)
  let y:=second (id : List Bool→List Bool) (id : List Bool→List Bool)
  let len:=unarySuccessor.comp (unaryAdd.comp ((length.comp x).pair (length.comp y)))
  let start:=x.pair (y.pair ((constant (prodCode id id) boolCode false).pair
    (constant (prodCode id id) (id : List Bool→List Bool) [])))
  let rep:=addStepP.iterateLinear 1 addStep_size
  let co:=(second (id : List Bool→List Bool) (prodCode boolCode id)).comp
    (second (id : List Bool→List Bool) (prodCode id (prodCode boolCode id)))
  let zs:=(second boolCode (id : List Bool→List Bool)).comp co
  exact (reverse.comp (zs.comp (rep.comp (len.pair start)))).congrFun (by intro x;rfl)

noncomputable def binaryAdd : Procedure (prodCode Nat.bits Nat.bits) Nat.bits
    (fun x=>x.1+x.2) :=
  ((normalize.comp wordAddP).precompose (fun x : ℕ×ℕ=>(x.1.bits,x.2.bits))).congrFun
    (by
      intro x
      change binaryValue (wordAdd (x.1.bits,x.2.bits))=x.1+x.2
      rw [wordAdd_value,binaryValue_bits,binaryValue_bits])

end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackListOps
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {α β : Type}

lemma fold_cons_append (xs ys : List α) : xs.foldl (fun ys a=>a::ys) ys=xs.reverse++ys := by
  induction xs generalizing ys with
  | nil=>rfl
  | cons a as ih=>simp only [List.foldl_cons,ih,List.reverse_cons,List.append_assoc,List.singleton_append]

lemma fold_map_cons_append (f : α→β) (xs : List α) (ys : List β) :
    xs.foldl (fun ys a=>f a::ys) ys=(xs.map f).reverse++ys := by
  induction xs generalizing ys with
  | nil=>rfl
  | cons a as ih=>simp only [List.foldl_cons,ih,List.map_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append]

lemma listCode_length_map_bound (eb : β→List Bool) (f : α→β) (xs : List α) (B : ℕ)
    (h : ∀ a∈xs,(eb (f a)).length≤B) :
    (listCode eb (xs.map f)).length≤xs.length*(2*B+2)+1 := by
  induction xs with
  | nil=>simp [listCode]
  | cons a as ih=>
    have ha:=h a (by simp)
    have hb:=ih (by intro b hb;exact h b (by simp [hb]))
    simp only [List.map_cons,listCode_length_cons,List.length_cons]
    nlinarith

namespace Procedure
variable (ea : α→List Bool)
noncomputable def listRevAppend (d : α) : Procedure (prodCode (listCode ea) (listCode ea))
    (listCode ea) (fun x=>x.1.reverse++x.2) :=
  (foldList d (listCons ea) Polynomial.X (by
    intro xs ys i
    rw [fold_cons_append]
    have hh:=listCode_length_append ea (xs.take i).reverse ys
    rw [listCode_length_rev] at hh
    have ht:=listCode_length_take_le ea i xs
    simp only [Polynomial.eval_X]
    omega)).congrFun (by intro x;exact fold_cons_append x.1 x.2)

noncomputable def listReverse (d : α) : Procedure (listCode ea) (listCode ea) List.reverse :=
  ((listRevAppend ea d).comp ((identity (listCode ea)).pair
    (constant (listCode ea) (listCode ea) []))).congrFun (by intro xs;exact List.append_nil _)

noncomputable def listAppend (d : α) : Procedure (prodCode (listCode ea) (listCode ea))
    (listCode ea) (fun x=>x.1++x.2) :=
  ((listRevAppend ea d).comp (((listReverse ea d).comp (first (listCode ea) (listCode ea))).pair
    (second (listCode ea) (listCode ea)))).congrFun (by intro x;exact congrArg (fun xs=>xs++x.2) (List.reverse_reverse x.1))

variable {ea} {eb : β→List Bool} {f : α→β}
noncomputable def listMap (d : α) (e : β) (p : Procedure ea eb f) :
    Procedure (listCode ea) (listCode eb) (List.map f) := by
  let step:=(listCons eb).comp ((p.comp (first ea (listCode eb))).pair (second ea (listCode eb)))
  let q:=Polynomial.X*(Polynomial.C 2*(Polynomial.X+p.bound)+Polynomial.C 2)+1+Polynomial.X
  let fold:=foldList d step q (by
    intro xs ys i
    change (listCode eb ((xs.take i).foldl (fun ys a=>f a::ys) ys)).length≤_
    rw [fold_map_cons_append]
    let L:=(listCode ea xs).length+(listCode eb ys).length
    have hh:=listCode_length_append eb ((xs.take i).map f).reverse ys
    rw [listCode_length_rev] at hh
    have hm:(listCode eb ((xs.take i).map f)).length≤(xs.take i).length*(2*(L+p.bound.eval L)+2)+1:=by
      apply listCode_length_map_bound
      intro a ha
      have hc:=(code_le_of_mem ea (List.mem_of_mem_take ha)).trans (Nat.le_add_right _ (listCode eb ys).length)
      have ho:=p.output_length_le a
      have hp:=eval_nat_mono p.bound hc
      dsimp only [L] at *
      omega
    have ht : (xs.take i).length≤L:=by
      have h1:=list_length_le_code ea xs
      simp only [List.length_take]
      dsimp [L];omega
    have hm':=(Nat.mul_le_mul_right (2*(L+p.bound.eval L)+2) ht)
    simp only [q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_one]
    change (listCode eb (((xs.take i).map f).reverse++ys)).length≤L*(2*(L+p.bound.eval L)+2)+1+L
    dsimp only [L] at *
    omega)
  let start:=(identity (listCode ea)).pair (constant (listCode ea) (listCode eb) [])
  exact ((listReverse eb e).comp (fold.comp start)).congrFun (by
    intro xs
    change (xs.foldl (fun ys a=>f a::ys) []).reverse=xs.map f
    rw [fold_map_cons_append,List.append_nil,List.reverse_reverse])
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackListLength
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {α : Type}
lemma fold_count (xs : List α) (n : ℕ) : xs.foldl (fun n _=>n+1) n=n+xs.length := by
  induction xs generalizing n with
  | nil=>simp
  | cons a as ih=>simp only [List.foldl_cons,ih,List.length_cons];omega
namespace Procedure
noncomputable def listLength (ea : α→List Bool) (d : α) :
    Procedure (listCode ea) Nat.bits List.length := by
  let step:=unarySuccessor.comp (second ea unaryCode)
  let rep:=foldList d step Polynomial.X (by
    intro xs n i
    change (unaryCode ((xs.take i).foldl (fun n _=>n+1) n)).length≤_
    rw [fold_count]
    simp only [unaryCode,List.length_replicate,Polynomial.eval_X,List.length_take]
    have hh:=list_length_le_code ea xs
    omega)
  let start:=(identity (listCode ea)).pair (constant (listCode ea) unaryCode 0)
  exact (unaryToBits.comp (rep.comp start)).congrFun (by intro xs;simpa only [Function.comp_apply,id_eq,Nat.zero_add] using fold_count xs 0)
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackTabulate
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {α β : Type}
def tabStep (f : α→ℕ→β) (s : ℕ×(α×List β)) : ℕ×(α×List β) :=
  (s.1+1,s.2.1,f s.2.1 s.1::s.2.2)
def tabCode (ea : α→List Bool) (eb : β→List Bool) := prodCode unaryCode (prodCode ea (listCode eb))
lemma tabStep_iterate (f : α→ℕ→β) (j i : ℕ) (a : α) (ys : List β) :
    (tabStep f)^[j] (i,a,ys)=(i+j,a,((List.range' i j).map (f a)).reverse++ys) := by
  induction j with
  | zero=>simp
  | succ j ih=>
    rw [Function.iterate_succ_apply',ih]
    simp only [tabStep,List.range'_1_concat,List.map_append,List.map_cons,List.map_nil,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
    simp only [Nat.add_assoc]
namespace Procedure
variable {ea : α→List Bool} {eb : β→List Bool} {f : α→ℕ→β}
noncomputable def tabStepP (p : Procedure (prodCode unaryCode ea) eb (fun x=>f x.2 x.1)) :
    Procedure (tabCode ea eb) (tabCode ea eb) (tabStep f) := by
  let i:=first unaryCode (prodCode ea (listCode eb))
  let rest:=second unaryCode (prodCode ea (listCode eb))
  let a:=(first ea (listCode eb)).comp rest
  let ys:=(second ea (listCode eb)).comp rest
  exact ((unarySuccessor.comp i).pair
    (a.pair ((listCons eb).comp ((p.comp (i.pair a)).pair ys)))).congrFun (by intro s;rfl)
noncomputable def tabulate (d : β)
    (p : Procedure (prodCode unaryCode ea) eb (fun x=>f x.2 x.1)) :
    Procedure (prodCode unaryCode ea) (listCode eb)
      (fun x=>(List.range x.1).map (f x.2)) := by
  let q:=(Polynomial.X+p.bound).comp (Polynomial.C 2*Polynomial.X+1)
  have hval (a : α) (i : ℕ) : (eb (f a i)).length≤q.eval (i+(ea a).length) := by
    have ho:=p.output_length_le (i,a)
    have hm:=eval_nat_mono (Polynomial.X+p.bound)
      (show (prodCode unaryCode ea (i,a)).length≤2*(i+(ea a).length)+1 by
        simp only [prodCode,pairBits_length,unaryCode,List.length_replicate];omega)
    simp only [Polynomial.eval_add,Polynomial.eval_X] at hm
    simpa only [q,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_one] using ho.trans hm
  let rep:=(tabStepP p).iterate (Polynomial.X*(Polynomial.C 2*q+Polynomial.C 5)) (by
    rintro n ⟨i,a,ys⟩ j hj
    rw [tabStep_iterate]
    have len0 : (tabCode ea eb (i,a,ys)).length=2*i+2*(ea a).length+(listCode eb ys).length+2 := by
      simp only [tabCode,prodCode,pairBits_length,unaryCode,List.length_replicate];omega
    have hv : ∀ k∈List.range' i j,(eb (f a k)).length≤q.eval (n+(tabCode ea eb (i,a,ys)).length) := by
      intro k hk
      have hk':=List.mem_range'.mp hk
      exact (hval a k).trans (eval_nat_mono q (by rw [len0];omega))
    have hmap:=listCode_length_map_bound eb (f a) (List.range' i j) _ hv
    have happ:=listCode_length_append eb (((List.range' i j).map (f a)).reverse) ys
    rw [listCode_length_rev] at happ
    simp only [List.length_range'] at hmap
    simp only [tabCode,prodCode,pairBits_length,unaryCode,List.length_replicate,
      Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X] at *
    nlinarith)
  let inputN:=first unaryCode ea
  let inputA:=second unaryCode ea
  let start:=(constant (prodCode unaryCode ea) unaryCode 0).pair
    (inputA.pair (constant (prodCode unaryCode ea) (listCode eb) []))
  let result:=((second ea (listCode eb)).comp
    (second unaryCode (prodCode ea (listCode eb)))).comp (rep.comp (inputN.pair start))
  exact ((listReverse eb d).comp result).congrFun (by
    rintro ⟨n,a⟩
    change (((tabStep f)^[n] (0,a,[])).2.2).reverse=(List.range n).map (f a)
    rw [tabStep_iterate,List.append_nil,List.reverse_reverse,List.range_eq_range'])
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackListWords
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
lemma flatten_length_le_code (xs : List (List Bool)) :
    xs.flatten.length ≤ (listCode (id : List Bool→List Bool) xs).length := by
  induction xs with
  | nil=>simp [listCode]
  | cons x xs ih=>
    simp only [List.flatten_cons,List.length_append,listCode_length_cons,id_eq]
    omega
lemma fold_append_words (xs : List (List Bool)) (ys : List Bool) :
    xs.foldl (fun ys x=>ys++x) ys=ys++xs.flatten := by
  induction xs generalizing ys with
  | nil=>simp
  | cons x xs ih=>simp [ih,List.append_assoc]
namespace Procedure
noncomputable def listJoinWords : Procedure (listCode (id : List Bool→List Bool)) id List.flatten := by
  let step:=(append.comp (swap (id : List Bool→List Bool) id))
  let rep:=foldList [] step Polynomial.X (by
    intro xs ys i
    change ((xs.take i).foldl (fun ys x=>ys++x) ys).length ≤ _
    rw [fold_append_words,List.length_append]
    have hh:=flatten_length_le_code (xs.take i)
    have ht:=listCode_length_take_le (id : List Bool→List Bool) i xs
    simp only [Polynomial.eval_X,id_eq]
    omega)
  exact (rep.comp ((identity (listCode (id : List Bool→List Bool))).pair
    (constant (listCode (id : List Bool→List Bool)) id []))).congrFun (by
      intro xs;change xs.foldl (fun ys x=>ys++x) []=xs.flatten
      simpa only [List.nil_append] using fold_append_words xs [])

end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackListFlatten
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {α : Type}
lemma fold_append_flatten (xss : List (List α)) (xs : List α) :
    xss.foldl (fun xs ys=>xs++ys) xs=xs++xss.flatten:=by
  induction xss generalizing xs with
  | nil=>simp
  | cons ys yss ih=>simp [ih,List.append_assoc]
lemma listCode_length_flatten_le (ea : α→List Bool) (xss : List (List α)) :
    (listCode ea xss.flatten).length≤(listCode (listCode ea) xss).length:=by
  induction xss with
  | nil=>simp [listCode]
  | cons xs xss ih=>
    simp only [List.flatten_cons,listCode_length_cons]
    have hh:=listCode_length_append ea xs xss.flatten
    omega
namespace Procedure
noncomputable def listFlatten (ea : α→List Bool) (d : α) :
    Procedure (listCode (listCode ea)) (listCode ea) List.flatten:=by
  let step:=(listAppend ea d).comp ((second (listCode ea) (listCode ea)).pair
    (first (listCode ea) (listCode ea)))
  let p:=foldList [] step Polynomial.X (by
    intro xss xs i
    change (listCode ea ((xss.take i).foldl (fun xs ys=>xs++ys) xs)).length≤_
    rw [fold_append_flatten]
    have hh:=listCode_length_append ea xs (xss.take i).flatten
    have hl:=listCode_length_flatten_le ea (xss.take i)
    have ht:=listCode_length_take_le (listCode ea) i xss
    simp only [Polynomial.eval_X];omega)
  exact (p.comp ((identity (listCode (listCode ea))).pair (constant _ (listCode ea) []))).congrFun (by
    intro xss;exact fold_append_flatten xss [])
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackSubtractor
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram

def borrowBit (a b c : Bool) : Bool := (!a && b) || (!a && c) || (b && c)

lemma difference_borrow (a b c : Bool) :
    (a.toNat : ℤ)-b.toNat-c.toNat=(sumBit a b c).toNat-2*(borrowBit a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

lemma binaryValue_lt (xs : List Bool) : binaryValue xs<2^xs.length := by
  induction xs with
  | nil=>simp [binaryValue]
  | cons b bs ih=>
    simp only [List.length_cons,binaryValue,pow_succ]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

abbrev SubState := AddState
abbrev subStateCode := addStateCode

def subStep (s : SubState) : SubState :=
  (s.1.tail,s.2.1.tail,
    borrowBit (s.1.headD false) (s.2.1.headD false) s.2.2.1,
    sumBit (s.1.headD false) (s.2.1.headD false) s.2.2.1 :: s.2.2.2)

def subInvariant (s : SubState) : ℤ :=
  (binaryValue s.2.2.2.reverse : ℤ)+2^s.2.2.2.length*
    ((binaryValue s.1 : ℤ)-binaryValue s.2.1-s.2.2.1.toNat)

lemma subInvariant_step (s : SubState) : subInvariant (subStep s)=subInvariant s := by
  have hx:=binaryValue_head_tail s.1
  have hy:=binaryValue_head_tail s.2.1
  have hh:=difference_borrow (s.1.headD false) (s.2.1.headD false) s.2.2.1
  simp only [subInvariant,subStep,List.reverse_cons,binaryValue_append,List.length_reverse,
    binaryValue,List.length_cons,pow_succ]
  push_cast
  have hx' : (binaryValue s.1 : ℤ)=(s.1.headD false).toNat+2*binaryValue s.1.tail:=by
    exact_mod_cast hx
  have hy' : (binaryValue s.2.1 : ℤ)=(s.2.1.headD false).toNat+2*binaryValue s.2.1.tail:=by
    exact_mod_cast hy
  rw [hx',hy']
  nlinarith [congrArg (fun n : ℤ=>2^s.2.2.2.length*n) hh]

lemma subInvariant_iterate (i : ℕ) (s : SubState) :
    subInvariant (subStep^[i] s)=subInvariant s := by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [Function.iterate_succ_apply',subInvariant_step,ih]

lemma subStep_tapes (i : ℕ) (s : SubState) :
    (subStep^[i] s).1=s.1.drop i ∧ (subStep^[i] s).2.1=s.2.1.drop i := by
  induction i with
  | zero=>simp
  | succ i ih=>
    rw [Function.iterate_succ_apply']
    simp only [subStep,ih.1,ih.2,List.tail_drop]
    trivial

def wordSubtract (x : List Bool×List Bool) : Bool×List Bool :=
  let s:=subStep^[x.1.length+x.2.length+1] (x.1,x.2,false,[])
  (s.2.2.1,s.2.2.2.reverse)

lemma wordSubtract_spec (x : List Bool×List Bool) :
    (binaryValue (wordSubtract x).2 : ℤ) -
      2^(wordSubtract x).2.length*((wordSubtract x).1.toNat : ℤ)=
      (binaryValue x.1 : ℤ)-binaryValue x.2 := by
  let s : SubState:=(x.1,x.2,false,[])
  let i:=x.1.length+x.2.length+1
  have hx : (subStep^[i] s).1=[]:=by
    rw [(subStep_tapes i s).1]
    exact List.drop_eq_nil_iff.mpr (by dsimp [s,i];omega)
  have hy : (subStep^[i] s).2.1=[]:=by
    rw [(subStep_tapes i s).2]
    exact List.drop_eq_nil_iff.mpr (by dsimp [s,i];omega)
  have hh:=subInvariant_iterate i s
  simp only [subInvariant,hx,hy,binaryValue,Int.natCast_zero,zero_sub] at hh
  simpa [wordSubtract,s,i,List.length_reverse,subInvariant,binaryValue,sub_eq_add_neg] using hh

lemma wordSubtract_borrow (x : List Bool×List Bool) :
    (wordSubtract x).1=decide (binaryValue x.1<binaryValue x.2) := by
  have hh:=wordSubtract_spec x
  have hl:=binaryValue_lt (wordSubtract x).2
  have hl' : (binaryValue (wordSubtract x).2 : ℤ)<2^(wordSubtract x).2.length:=by
    exact_mod_cast hl
  cases hb : (wordSubtract x).1 <;> simp only [hb,Bool.toNat_false,Bool.toNat_true,
    Int.natCast_zero,Int.natCast_one,mul_zero,mul_one,sub_zero] at hh
  · symm;apply decide_eq_false;omega
  · symm;apply decide_eq_true;omega

lemma wordSubtract_value (x : List Bool×List Bool) :
    (if (wordSubtract x).1 then 0 else binaryValue (wordSubtract x).2)=
      binaryValue x.1-binaryValue x.2 := by
  have hh:=wordSubtract_spec x
  have hb:=wordSubtract_borrow x
  cases hc : (wordSubtract x).1
  · simp only [hc,Bool.false_eq_true,ite_false,Bool.toNat_false,Int.natCast_zero,mul_zero,sub_zero] at *
    omega
  · simp only [hc,ite_true,true_eq_decide_iff] at *
    omega

lemma subStep_size (s : SubState) :
    (subStateCode (subStep s)).length≤(subStateCode s).length+1 := by
  simp only [subStateCode,addStateCode,subStep,prodCode,pairBits_length,id_eq,Procedure.boolCode,
    List.length_cons,List.length_tail]
  omega

end ExactQuantumFactoring.BitStackProgram
end

end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRecords
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

open BurstRAM RAMSerialization

def putFields : List (Fin 5) → FiniteRoutine Port
  | [] => .ret
  | j :: js => (appendWord (.field j)).followedBy (putFields js)

def words (s : Stacks Port) (js : List (Fin 5)) : List Bool := js.flatMap (fun j => s (.field j))

/-- The one-record callback. The tag selects initialization, read or write
and all fields already occupy the paper's fixed word width. -/
def appendRecord : FiniteRoutine Port := .ofRoutine
  (Routine.popCase Port.remaining (Routine.halt false) (Routine.halt false)
    (putFields (List.finRange 5)).body)

/-- Bank after record emission, with the new free-slot tally and the reversed record encoding
prepended to the buffer. -/
def emitted (s : Stacks Port) (left encoded : List Bool) : Stacks Port :=
  Function.update (Function.update s .remaining left) .reverseBuffer (encoded.reverse ++ s .reverseBuffer)

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRecordClose
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

open Routine

def zeros : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => (appendWord .zeros).followedBy (zeros k)

/-- Append one zero record for each unary mark left after probe emission. -/
def pad : FiniteRoutine Port := .ofRoutine
  (popLoop Port.remaining (fun _ => true) (halt false) (zeros 5).body)

/-- Pop the completed reverse buffer onto the output stack. -/
def reverse : FiniteRoutine Port := .ofRoutine
  (popLoop Port.reverseBuffer (fun _ => true) (push Port.output false) (push Port.output true))

/-- Pad every unused slot with a zero record, then reverse the buffer to obtain the sorting
input in record order. -/
def close : FiniteRoutine Port := pad.followedBy reverse

def cells (s : Stacks Port) (remaining : ℕ) (buf out : List Bool) : Stacks Port
  | .remaining => List.replicate remaining true
  | .reverseBuffer => buf
  | .output => out
  | j => s j

open RAMSerialization

/-- The same byte sequence emitted by consecutive `appendRecord` calls. -/
def serialized {w : ℕ} (hw : 2 ≤ w) (records : List (Option (WordRecord w))) : List Bool :=
  records.flatMap (fun r => List.ofFn ((recordFormat hw).encode r))

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.QuantumFactoring.Procedure
section

namespace OAI

section
namespace ExactQuantumFactoring.BitStackProgram

namespace Procedure
noncomputable def subStepP : Procedure subStateCode subStateCode subStep := by
  let x:=first (id : List Bool→List Bool) (prodCode id (prodCode boolCode id))
  let rem:=second (id : List Bool→List Bool) (prodCode id (prodCode boolCode id))
  let y:=(first (id : List Bool→List Bool) (prodCode boolCode id)).comp rem
  let co:=(second (id : List Bool→List Bool) (prodCode boolCode id)).comp rem
  let c:=(first boolCode (id : List Bool→List Bool)).comp co
  let zs:=(second boolCode (id : List Bool→List Bool)).comp co
  let bits:=(head.comp x).pair ((head.comp y).pair c)
  let newc:=(ofBool₃ boolCode borrowBit).comp bits
  let newb:=(ofBool₃ boolCode sumBit).comp bits
  exact ((tail.comp x).pair ((tail.comp y).pair
    (newc.pair (cons.comp (newb.pair zs))))).congrFun (by intro s;rfl)

noncomputable def wordSubtractP :
    Procedure (prodCode (id : List Bool→List Bool) id) (prodCode boolCode id) wordSubtract := by
  let x:=first (id : List Bool→List Bool) (id : List Bool→List Bool)
  let y:=second (id : List Bool→List Bool) (id : List Bool→List Bool)
  let len:=unarySuccessor.comp (unaryAdd.comp ((length.comp x).pair (length.comp y)))
  let start:=x.pair (y.pair ((constant (prodCode id id) boolCode false).pair
    (constant (prodCode id id) (id : List Bool→List Bool) [])))
  let rep:=subStepP.iterateLinear 1 subStep_size
  let co:=(second (id : List Bool→List Bool) (prodCode boolCode id)).comp
    (second (id : List Bool→List Bool) (prodCode id (prodCode boolCode id)))
  let c:=(first boolCode (id : List Bool→List Bool)).comp co
  let zs:=(second boolCode (id : List Bool→List Bool)).comp co
  exact ((c.pair (reverse.comp zs)).comp (rep.comp (len.pair start))).congrFun (by intro x;rfl)

noncomputable def binaryLt : Procedure (prodCode Nat.bits Nat.bits) boolCode
    (fun x=>decide (x.1<x.2)) :=
  (((first boolCode (id : List Bool→List Bool)).comp wordSubtractP).precompose
    (fun x : ℕ×ℕ=>(x.1.bits,x.2.bits))).congrFun
      (by
        intro x
        change (wordSubtract (x.1.bits,x.2.bits)).1=decide (x.1<x.2)
        rw [wordSubtract_borrow,binaryValue_bits,binaryValue_bits])

noncomputable def binaryLe : Procedure (prodCode Nat.bits Nat.bits) boolCode
    (fun x=>decide (x.1≤x.2)) :=
  (boolNot.comp (binaryLt.comp (swap Nat.bits Nat.bits))).congrFun (by
    intro x
    change (!(decide (x.2<x.1)))=decide (x.1≤x.2)
    simp only [← decide_not,Nat.not_lt])

noncomputable def binarySub : Procedure (prodCode Nat.bits Nat.bits) Nat.bits
    (fun x=>x.1-x.2) :=
  (((choose normalize (constant (id : List Bool→List Bool) Nat.bits 0)).comp
    wordSubtractP).precompose (fun x : ℕ×ℕ=>(x.1.bits,x.2.bits))).congrFun
      (by
        intro x
        change (if (wordSubtract (x.1.bits,x.2.bits)).1 then 0 else
          binaryValue (wordSubtract (x.1.bits,x.2.bits)).2)=x.1-x.2
        rw [wordSubtract_value,binaryValue_bits,binaryValue_bits])
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackMultiplier
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram

lemma bits_length_mono {a b : ℕ} (h : a≤b) : a.bits.length≤b.bits.length := by
  simpa only [Nat.size_eq_bits_len] using Nat.size_le_size h

lemma bits_length_value (xs : List Bool) : (binaryValue xs).bits.length≤xs.length := by
  rw [Nat.size_eq_bits_len,Nat.size_le]
  exact binaryValue_lt xs

lemma bits_length_add (a b : ℕ) : (a+b).bits.length≤a.bits.length+b.bits.length+1 := by
  rw [Nat.size_eq_bits_len,Nat.size_le]
  have ha:=Nat.lt_size_self a
  have hb:=Nat.lt_size_self b
  have hap : 2^a.size≤2^(a.bits.length+b.bits.length):=by
    apply Nat.pow_le_pow_right (by omega)
    simp only [Nat.size_eq_bits_len];omega
  have hbp : 2^b.size≤2^(a.bits.length+b.bits.length):=by
    apply Nat.pow_le_pow_right (by omega)
    simp only [Nat.size_eq_bits_len];omega
  rw [pow_succ]
  omega

lemma bits_length_mul (a b : ℕ) : (a*b).bits.length≤a.bits.length+b.bits.length := by
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_add]
  have h:=Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)
  simpa only [Nat.size_eq_bits_len] using h

lemma bits_length_pow2 (n : ℕ) : (2^n).bits.length=n+1 := by
  rw [Nat.size_eq_bits_len,Nat.size_pow]

def mulZeroStep (x : ℕ×ℕ) : ℕ×ℕ := (x.1,2*x.2)
def mulOneStep (x : ℕ×ℕ) : ℕ×ℕ := (x.1,2*x.2+x.1)

lemma mul_fold (xs : List Bool) (x : ℕ×ℕ) :
    xs.foldl (bitAction mulZeroStep mulOneStep) x=
      (x.1,x.1*binaryValue xs.reverse+2^xs.length*x.2) := by
  induction xs generalizing x with
  | nil=>simp [binaryValue]
  | cons b bs ih=>
    rw [List.foldl_cons,ih]
    simp only [List.reverse_cons,binaryValue_append,List.length_reverse,List.length_cons,
      binaryValue,pow_succ]
    cases b <;> simp [bitAction,mulZeroStep,mulOneStep] <;> ring

namespace Procedure
noncomputable def mulZeroStepP : Procedure (prodCode Nat.bits Nat.bits)
    (prodCode Nat.bits Nat.bits) mulZeroStep :=
  ((first Nat.bits Nat.bits).pair (double.comp (second Nat.bits Nat.bits))).congrFun (by intro x;rfl)
noncomputable def mulOneStepP : Procedure (prodCode Nat.bits Nat.bits)
    (prodCode Nat.bits Nat.bits) mulOneStep := by
  let first:=first Nat.bits Nat.bits
  let second:=second Nat.bits Nat.bits
  exact (first.pair (binaryAdd.comp ((double.comp second).pair first))).congrFun (by intro x;rfl)

noncomputable def mulFoldP : Procedure (prodCode id (prodCode Nat.bits Nat.bits))
    (prodCode Nat.bits Nat.bits) (fun x=>x.1.foldl (bitAction mulZeroStep mulOneStep) x.2) :=
  foldBits mulZeroStepP mulOneStepP (Polynomial.C 3*Polynomial.X+Polynomial.C 3) (by
    intro xs x i
    rw [mul_fold]
    simp only [prodCode,pairBits_length]
    have hs:=bits_length_add (x.1*binaryValue (xs.take i).reverse) (2^(xs.take i).length*x.2)
    have hm:=bits_length_mul x.1 (binaryValue (xs.take i).reverse)
    have hn:=bits_length_mul (2^(xs.take i).length) x.2
    have hv:=bits_length_value (xs.take i).reverse
    rw [List.length_reverse] at hv
    rw [bits_length_pow2] at hn
    have hl : (xs.take i).length≤xs.length:=by simp only [List.length_take];omega
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    omega)

noncomputable def binaryMul : Procedure (prodCode Nat.bits Nat.bits) Nat.bits
    (fun x=>x.1*x.2) := by
  let first:=first Nat.bits Nat.bits
  let second:=second Nat.bits Nat.bits
  let bits : Procedure Nat.bits (id : List Bool→List Bool) Nat.bits:=
    (identity (id : List Bool→List Bool)).precompose Nat.bits
  let start:=(reverse.comp (bits.comp second)).pair
    (first.pair (constant (prodCode Nat.bits Nat.bits) Nat.bits 0))
  exact ((Procedure.second Nat.bits Nat.bits).comp (mulFoldP.comp start)).congrFun (by
    intro x
    simp [mul_fold,binaryValue_bits])
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortGather
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

open Routine

def emit (x : Bool) := (push Port.block x).followedBy (push Port.output x)

def emitRecord : FiniteRoutine Port :=
  .ofRoutine (popLoop Port.recordBack (fun _ => true) (emit false) (emit true))

def rewindPrefix : FiniteRoutine Port :=
  .ofRoutine (popLoop Port.saved (fun _ => true) (push Port.block false) (push Port.block true))

/-- Consume a unary record offset, preserve its source block, and prepend the selected
record to the destination. All temporary stacks are cleared on return. -/
def fetch : FiniteRoutine Port :=
  ((skip.followedBy select).followedBy emitRecord).followedBy rewindPrefix

/-- Tick allowance to skip i five-word records, fetch the next one and restore both it and the
skipped prefix to the block. -/
def cost (i w : ℕ) := i*(40*w+12)+45*w+14

open RAMSerialization

end RAMTape.SortGather

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TallyPrograms
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally

/-- A finite-control routine on unary registers together with its register update, exact
instruction count, and a proof that it realizes both on ready inputs. -/
structure Program (K : Type) [DecidableEq K] where
  /-- The finite type of local control labels of the tally routine. -/
  Q : Type
  [finite : Fintype Q]
  /-- The executable stack routine implementing the tally register update. -/
  code : Routine K Q
  /-- The final natural-number register state specified for each initial tally state. -/
  eval : State K → State K
  /-- The exact number of stack instructions used by the tally routine on a ready input. -/
  work : State K → ℕ
  /-- The precondition on the initial tally registers under which the specified update and
  instruction count hold. -/
  ready : State K → Prop
  spec : ∀ s, ready s → code.Runs (work s) (encode s) (encode (eval s))

attribute [instance] Program.finite

namespace Program

variable {K : Type} [DecidableEq K]

/-- Link the two finite controls at the normal-return boundary. -/
@[simps eval work ready]
def seq (a b : Program K) : Program K where
  Q := a.Q ⊕ b.Q
  code := a.code.followedBy b.code
  eval s := b.eval (a.eval s)
  work s := a.work s + b.work (a.eval s)
  ready s := a.ready s ∧ b.ready (a.eval s)
  spec s h := (a.spec s h.1).followedBy (b.spec _ h.2)

/-- Add a preserved source to the destination. -/
@[simps eval work ready]
def copy (src dst tmp : K) (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) : Program K where
  Q := _
  code := copyAdd src dst tmp
  eval s := Function.update s dst (s dst + s src)
  work s := 5 * s src + 2
  ready s := s tmp = 0
  spec s := copyAdd_runs src dst tmp hsd hst hdt s

/-- Add the product of the two preserved sources to the destination. -/
@[simps eval work ready]
def mul (lhs rhs dst outer tmp : K) (hd : [lhs, rhs, dst, outer, tmp].Nodup) : Program K where
  Q := _
  code := mulAdd lhs rhs dst outer tmp
  eval s := Function.update s dst (s dst + s lhs * s rhs)
  work s := s lhs * (5 * s rhs + 6) + 2
  ready s := s outer = 0 ∧ s tmp = 0
  spec s h := mulAdd_runs lhs rhs dst outer tmp hd s h.1 h.2

end Program
end RAMTape.Tally

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.TallyConstants
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.Tally.Program

variable {K : Type} [DecidableEq K]

/-- Adds the fixed constant to one unary register in one push per mark followed by a return. -/
@[simps eval work ready]
def addConst (k : K) (a : ℕ) : Program K where
  Q := Fin (a+1)
  code := addConstant k a
  eval s := Function.update s k (s k+a)
  work _ := a+1
  ready _ := True
  spec s _ := addConstant_runs k a s

/-- Empties one unary register in twice its initial value plus one stack instructions. -/
@[simps eval work ready]
def clear (k : K) : Program K where
  Q := _
  code := Tally.clear k
  eval s := Function.update s k 0
  work s := 2*s k+1
  ready _ := True
  spec s _ := clear_runs k s

end RAMTape.Tally.Program

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSiteFuel
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SiteFuel

open Tally

/-- Unary tallies for input length, bucket size, word width, instruction fuel, call credits,
choice bits, and arithmetic scratch. -/
inductive Port where
  | length | bucket | word | fuel | credit | choice | acc | sum | outer | tmp
  deriving DecidableEq

instance : Fintype Port := derive_fintype% Port

/-- Initial allowance-computation state containing only the input length, bucket capacity, and
word width. -/
def initial (n H w : ℕ) : State Port
  | .length => n
  | .bucket => H
  | .word => w
  | _ => 0

/-- Intermediate state with the input length raised to the fixed exponent on the fuel counter. -/
def powered (n H w u : ℕ) : State Port :=
  Function.update (initial n H w) .fuel (n^u)

/-- State with fuel `n^u`, call credits `2*H - 1`, and choice-string bound `2*H*(n^u + w)` in
unary. -/
def result (n H w u : ℕ) : State Port :=
  Function.update (Function.update (powered n H w u) .credit (2*H-1)) .choice (2*H*(n^u+w))

def round : Tally.Program Port :=
  (Tally.Program.mul .fuel .length .acc .outer .tmp (by decide)).seq <|
  (Tally.Program.clear .fuel).seq <|
  (Tally.Program.copy .acc .fuel .tmp (by decide) (by decide) (by decide)).seq <|
  Tally.Program.clear .acc

/-- Unary program computing the fixed power of the input length by starting with one and
multiplying in each round. -/
def power : ℕ → Tally.Program Port
  | 0 => Tally.Program.addConst .fuel 1
  | u+1 => (power u).seq round

def decrement (src : Port) : Tally.Program Port where
  Q := _
  code := Routine.popCase src Routine.ret Routine.ret Routine.ret
  eval s := Function.update s src (s src - 1)
  work _ := 2
  ready _ := True
  spec s _ := by
    cases h : s src with
    | zero =>
      have hs := Routine.runs_popCase_empty src Routine.ret Routine.ret Routine.ret
        (s := encode s) (by simp [encode, h]) (Routine.runs_ret _)
      have he : Function.update s src (s src-1) = s := by
        rw [show s src-1 = s src by omega, Function.update_eq_self]
      rw [h] at he
      rw [he]
      exact hs
    | succ k =>
      have hs := Routine.runs_popCase_true src Routine.ret Routine.ret Routine.ret
        (s := encode s) (tail := List.replicate k true) (by simp [encode, h, List.replicate_succ])
        (Routine.runs_ret _)
      simpa only [h, Nat.add_sub_cancel, encode_update] using hs

def bounds : Tally.Program Port :=
  let addBucket := Tally.Program.copy Port.bucket Port.credit Port.tmp (by decide) (by decide) (by decide)
  addBucket.seq <| addBucket.seq <|
  (Tally.Program.copy .fuel .sum .tmp (by decide) (by decide) (by decide)).seq <|
  (Tally.Program.copy .word .sum .tmp (by decide) (by decide) (by decide)).seq <|
  (Tally.Program.mul .credit .sum .choice .outer .tmp (by decide)).seq <|
  (decrement .credit).seq <| Tally.Program.clear .sum

/-- Compute private instruction fuel and use it to prepare the call-credit and choice-string
tallies. -/
def program (u : ℕ) : Tally.Program Port := (power u).seq bounds

end RAMTape.SiteFuel

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstProbeEntry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstEntry

open VPVNP BurstRAM RAMTape

/-- Physical operands of the guard, the loop countdown, the decoder reversal scratch
and the private input stack that the loop will populate. -/
inductive Port
  | guard (p : TeamBurstGuard.Port)
  | marks
  | high
  | privateInput
  deriving DecidableEq, Fintype

/-- The guard scratch and the three additional ports are clean at callback entry. -/
structure Ready {w : ℕ} (a q c : Word w) (s : Stacks Port) : Prop where
  /-- Little-endian operands and empty comparison scratch. -/
  operands : TeamBurstGuard.Ready a q c (s ∘ Port.guard)
  /-- The old countdown has been consumed. -/
  marks : s .marks = []
  /-- The decoder starts with empty reversal scratch. -/
  high : s .high = []
  /-- The private submachine receives a fresh input buffer. -/
  input : s .privateInput = []

def check := TeamBurstGuard.program.onPorts Port.guard
abbrev flag := Port.guard .flag

def marked (s : Stacks Port) (b : Bool) := Function.update s flag (b :: s flag)

def decodePorts : AffinePin.Index.Port → Port
  | .bits => .guard .lengthCopy
  | .high => .high
  | .index => .marks
  | .tmp => .guard .temp

def load : FiniteRoutine Port :=
  (SuccessorFields.prependCopy (.guard .length) (.guard .lengthCopy) (.guard .temp)).followedBy
    (AffinePin.Index.decode.onPorts decodePorts)

/-- A single fixed physical entry, independent of word width, cap and burst length. -/
def program : FiniteRoutine Port :=
  check.followedBy (.ofRoutine (Routine.popCase flag (.halt false) (.halt false) load.body))

/-- Post-entry bank. The sole change is the installation of the unary countdown. -/
def prepared (s : Stacks Port) (q : ℕ) := Function.update s .marks (List.replicate q true)

/-- The invalid branch of the finite table contains a literal rejecting halt. -/
def rejection : program.State := .inr (.inr (.inr (.inl ())))

end TeamBurstEntry

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputHeader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP RAMTape InputReader SuccessorFields

/-- Named stacks for the full original input, its separate parameter-reader copy, and
the bit-to-tally decoder. Each destination counter is a distinct input-cutter port. -/
inductive Port
  | cut (p : InputPort)
  | peek (p : InputPort)
  | bits | high | scratch
  deriving DecidableEq, Fintype

/-- The binary counts specify the input-memory and physical routing lengths. -/
inductive LengthField | memory | routing
  deriving DecidableEq

/-- The public unary counter obtained after decoding a length parameter. -/
def counter : LengthField → Port
  | .memory => .cut .count
  | .routing => .cut .incidentCount

def readPorts : Option Unit → Port
  | none => .peek .input
  | some _ => .bits

def decodePorts (f : LengthField) : AffinePin.Index.Port → Port
  | .bits => .bits
  | .high => .high
  | .index => counter f
  | .tmp => .scratch

/-- Read one tagged binary public length and expand its little-endian bits into a unary
count. The large unary count exists only on work stacks. -/
def readLength (f : LengthField) : FiniteRoutine Port :=
  ((FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts readPorts).followedBy
    (AffinePin.Index.decode.onPorts (decodePorts f))

def copyInput : FiniteRoutine Port :=
  prependCopy (.cut .input) (.peek .input) .scratch

def readPrefix : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine InputReader.prefixRoutine).onPorts Port.peek

/-- Look at the machine table, then read both length parameters. -/
def header : FiniteRoutine Port :=
  (copyInput.followedBy readPrefix).followedBy ((readLength .memory).followedBy (readLength .routing))

/-- The two tagged binary fields follow the prefix and are themselves part of the literal. -/
def parameters (memory routing : List Bool) : List Bool :=
  Evaluator.InputBank.fieldBits memory ++ Evaluator.InputBank.fieldBits routing

/-- Input bank before any tape bit is consumed. -/
def initial (raw : List Bool) : Stacks Port
  | .cut .input => raw
  | _ => []

/-- Retained raw tape and parsed counters. The peek and prefix stacks also preserve the
public parser's remaining data, allowing another fixed public field to be read later. -/
def prepared (raw savedPrefix rest : List Bool) (mem inc : ℕ) : Stacks Port
  | .cut .input => raw
  | .peek .input => rest
  | .peek .prefix => savedPrefix
  | .cut .count => List.replicate mem true
  | .cut .incidentCount => List.replicate inc true
  | _ => []

end TeamTapeInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortGatherPreserve
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortGather

variable {K : Type}

/-- Copy the live unary row index into private scratch before fetching the record, preserving
the caller's index for the next operation. -/
def fetchPreserving (ports : Port → K) (index : K) : FiniteRoutine K :=
  (SuccessorFields.prependCopy index (ports .offset) (ports .widthBack)).followedBy
    (fetch.onPorts ports)

variable [DecidableEq K]

end RAMTape.SortGather

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortBoundary
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortBoundary

open EvaluatorRadixDivision (reverseOnto reverseOnto_runs)

/-- Stacks holding the current and next blocks, sent and received incident data, word width,
slot count and two temporary buffers. -/
inductive Port where
  | current | next | crossSend | crossReceive | width | slots | scratch1 | scratch2
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

def gatherPorts : SortGather.Port → Port
  | .block => .crossReceive
  | .offset => .scratch1
  | .width => .width
  | .widthBack => .crossSend
  | .saved => .scratch2
  | .recordBack => .current
  | .output => .next

def copySlots := SuccessorFields.prependCopy Port.slots .scratch1 .scratch2

/-- Separate the leading block of the incident stream in forward bit order. -/
def splitCross : FiniteRoutine Port :=
  (copySlots.followedBy (SortGather.skip.onPorts gatherPorts)).followedBy
    (reverseOnto .scratch2 .crossSend)

/-- Tick cost for separating a complete outgoing block of five-word records from the incident
stream and restoring it in forward bit order. -/
def splitCost (slots w : ℕ) := slots*(40*w+17)+4

def clearCurrent : FiniteRoutine Port := .ofRoutine {
  entry := ()
  code := fun _ => .pop .current fun b => b.map fun _ => () }

/-- Install the completed row outputs as the input of the following layer. -/
def advance : FiniteRoutine Port := clearCurrent.followedBy (reverseOnto .next .current)

end RAMTape.SortBoundary

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowPorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open Boundary RAMSort RAMBoundary

/-- Stacks for a sorting row, including the current and next blocks, remote streams, row
offsets, comparator orientation, and validity flags. -/
inductive Port
  | current | next | crossSend | crossReceive | width | row | partner | orientation | localFlag
  | lookup | saved | widthBack | recordBack | left | right | savedLeft | savedRight | selectTmp | flags
  deriving DecidableEq

instance : Fintype Port := derive_fintype% _

/-- Which locally fetched record to stage, the current row's record or its partner's. -/
inductive Operand | first | other
  deriving DecidableEq

/-- Select the unary row offset or partner offset used to fetch this operand. -/
def Operand.index : Operand → Port | .first => .row | .other => .partner
/-- Select the left or right staging stack for the fetched operand. -/
def Operand.destination : Operand → Port | .first => .left | .other => .right

/-- Connect the block reader to the current block, scratch stacks, and this operand's
destination. -/
def fetchPorts (operand : Operand) : SortGather.Port → Port
  | .block => .current
  | .offset => .lookup
  | .width => .width
  | .widthBack => .widthBack
  | .saved => .saved
  | .recordBack => .recordBack
  | .output => operand.destination

/-- Fetch the indexed record from the current block while preserving the operand's offset. -/
def fetch (operand : Operand) : FiniteRoutine Port :=
  SortGather.fetchPreserving (fetchPorts operand) operand.index

/-- Scratch and the word-width register required by a materialized array lookup. -/
structure FetchReady (w : ℕ) (s : Stacks Port) : Prop where
  width : s .width = List.replicate w true
  lookup : s .lookup = []
  widthBack : s .widthBack = []
  saved : s .saved = []
  recordBack : s .recordBack = []

/-- The computed partner offset is private to one row. Discard it when
returning control to the outer traversal. -/
def clearPartner : FiniteRoutine Port :=
  .ofRoutine (Routine.popLoop Port.partner (fun _ => true) Routine.ret Routine.ret)

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortLayerRowsPorts
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortLayerRows

open BurstRAM RAMSort RAMBoundary

/-- Site address, stage counters, observed wire bits and scratch stacks used when computing the
comparator's partner and orientation. -/
inductive Extra
  | site | phase | stride | observed (axis : SortRowAddress.Axis) | bits | count | rev | tmp
  deriving DecidableEq, Fintype

/-- Combine the record-operation ports with the additional ports for computing a row's address
and partner. -/
abbrev Data := SortRow.Port ⊕ Extra
/-- The layer's data stacks together with the row iterator's binary and unary counters. -/
abbrev Port := Data ⊕ SortOffsets.Port

/-- Connect the record routine's row offset to the iterator's unary counter and its other
operands to the layer data. -/
def rowPorts : SortRow.Port → Port
  | .row => .inr .unary
  | p => .inl (.inl p)

/-- Route the address computation to the iterator's binary row index, preserved site and stage
parameters, and its decision and scratch stacks. -/
def addressPorts : SortRowAddress.Port → Port
  | .row => .inr .index
  | .site => .inl (.inr .site)
  | .index .phase => .inl (.inr .phase)
  | .index .stride => .inl (.inr .stride)
  | .orientation => .inl (.inl .orientation)
  | .offset => .inl (.inl .partner)
  | .localFlag => .inl (.inl .localFlag)
  | .observed a => .inl (.inr (.observed a))
  | .bits => .inl (.inr .bits)
  | .count => .inl (.inr .count)
  | .rev => .inl (.inr .rev)
  | .tmp => .inl (.inr .tmp)

/-- The site and stage data shared by consecutive visits. Only the accumulated
output, the two exchange streams, and the list of flags change during a layer. -/
def bank {d : ℕ} (v : Word d) (a j w : ℕ)
    (current next send recv flags : List Bool) : Stacks Data
  | .inl .current => current
  | .inl .next => next
  | .inl .crossSend => send
  | .inl .crossReceive => recv
  | .inl .width => List.replicate w true
  | .inl .flags => flags
  | .inr .site => wordBits v
  | .inr .phase => List.replicate a true
  | .inr .stride => List.replicate j true
  | _ => []

/-- This wire keeps the smaller record precisely when the stride bit and phase bit of its
global wire index agree. -/
def keepMin {h d : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h) : Bool :=
  let g := v.val * 2^h + i.val
  g.testBit s.stride == g.testBit s.phase

/-- For an in-site stride, toggle its bit in the row index to find the partner. A cross-site
comparator uses the same row at the peer site. -/
def peerIndex {h d : ℕ} (s : Stage (h+d)) (i : Word h) : Word h :=
  if hj : s.stride < h then ⟨partner s.stride i, partner_lt i.isLt hj⟩ else i

/-- The prepared row has its three address outputs installed in the record
routine's input ports, with every other port equal to the callback's entry. -/
def prepared {h d : ℕ} (s : Stage (h+d)) (v : Word d) (i : Word h) (data : Stacks Data) : Stacks Port :=
  let orig := SortOffsets.visit data i
  fun p => match p with
    | .inl (.inl .orientation) => [keepMin s v i]
    | .inl (.inl .localFlag) => [decide (s.stride < h)]
    | .inl (.inl .partner) => List.replicate (peerIndex s i).val true
    | _ => orig p

end RAMTape.SortLayerRows

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortRowModel
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortRow

open RAMBoundary Boundary

/-- Source of the right comparison operand, either the fetched local partner, the outgoing
record, or the incoming record. -/
inductive RightSource | localRegister | outgoing | incoming
  deriving DecidableEq

/-- Select the row stack holding the right operand for this source. -/
def RightSource.port : RightSource → Port
  | .localRegister => .right
  | .outgoing => .crossSend
  | .incoming => .crossReceive

/-- Wire a record comparator into the row stacks, sending its output to the next block and its
validity bit to the flags stack. -/
def comparePorts (src : RightSource) : Sorter.Port → Port
  | .left => .left
  | .right => src.port
  | .width => .width
  | .widthBack => .widthBack
  | .savedLeft => .savedLeft
  | .savedRight => .savedRight
  | .tmp => .selectTmp
  | .next => .next
  | .valid => .flags

variable {w B : ℕ}

/-- Choose the smaller or larger raw record according to the comparator orientation, choosing
the first on a minimum tie and the second on a maximum tie. -/
def chosen (keepMin : Bool) (a b : RawSlot w) : RawSlot w :=
  if Sorter.leDecision (Sorter.expected a b) == keepMin then a else b

/-- Test that both raw slots have canonical record tags. -/
def selectOK (a b : RawSlot w) : Bool :=
  Sorter.canonical (fun i => SuccessorTags.Tag.ofNat (a i).val) &&
    Sorter.canonical (fun i => SuccessorTags.Tag.ofNat (b i).val)

/-- Test canonicality of both slots and equality according to the record comparator. -/
def verifyOK (a b : RawSlot w) : Bool := selectOK a b && Sorter.equalDecision (Sorter.expected a b)

/-- All sources of a prepared row except the two cross-site streams. -/
structure Ready (s : Stacks Port) (block : Fin B → RawSlot w) (i j : Fin B)
    (localStride keepMin : Bool) : Prop extends FetchReady w s where
  block_eq : s .current = blockBytes (List.ofFn block)
  row_eq : s .row = List.replicate i.val true
  partner_eq : s .partner = List.replicate j.val true
  orientation : s .orientation = [keepMin]
  localFlag : s .localFlag = [localStride]
  left : s .left = []
  right : s .right = []
  savedLeft : s .savedLeft = []
  savedRight : s .savedRight = []
  selectTmp : s .selectTmp = []

/-- Terminal register values of one row. A cross-site row pushes its verify
flag first and its select flag second. -/
def result (s : Stacks Port) (keepMin : Bool) (a b : RawSlot w)
    (sent : Option (RawSlot w)) (sendTail receiveTail : List Bool) : Stacks Port
  | .partner | .orientation | .localFlag => []
  | .next => (recordBytes (chosen keepMin a b)).reverse ++ s .next
  | .flags => selectOK a b :: (sent.elim (s .flags) (fun x => verifyOK a x :: s .flags))
  | .crossSend => sendTail
  | .crossReceive => receiveTail
  | p => s p

end RAMTape.SortRow

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeRecordBuffer
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.RecordBuffer

open BurstRAM RAMMemory RAMSerialization

variable {w H : ℕ}

/-- Between emissions all output bits are on the reverse buffer, and every
free slot is represented by one true mark. -/
structure Holds (hw : 2 ≤ w) (H : ℕ) (records : List (WordRecord w)) (s : Stacks Port) : Prop where
  fit : records.length ≤ 4*H
  scratch : s .temp = []
  zeros : s .zeros = List.replicate w false
  remaining : s .remaining = List.replicate (4*H-records.length) true
  buffer : s .reverseBuffer = (serialized hw (records.map some)).reverse
  output : s .output = []

/-- The remaining indices return the unique empty slot. -/
def slots (H : ℕ) (records : List (WordRecord w)) : Fin (4*H) → Option (WordRecord w) :=
  fun i => records[i.val]?

theorem slots_list (H : ℕ) (records : List (WordRecord w)) (hfit : records.length ≤ 4*H) :
    List.ofFn (slots H records) = records.map some ++ List.replicate (4*H-records.length) none := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 4*H
  · rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hj), List.getElem_ofFn]
    change some (records[j]?) = _
    by_cases h : j < records.length
    · rw [List.getElem?_append_left (by simpa using h), List.getElem?_map, List.getElem?_eq_getElem h]
      rfl
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h), List.length_map,
        List.getElem?_eq_none (Nat.le_of_not_gt h)]
      simp [show j-records.length < 4*H-records.length by omega]
  · have hl : (records.map some ++ List.replicate (4*H-records.length) (none : Option (WordRecord w))).length
        = 4*H := by simp only [List.length_append, List.length_map, List.length_replicate]; omega
    rw [List.getElem?_eq_none (by simp only [List.length_ofFn]; omega),
      List.getElem?_eq_none (by rw [hl]; omega)]

end RAMTape.RecordBuffer

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputEmitWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape TapeWord

/-- The unread input, the running address, and the physical record buffer. -/
inductive Port where
  | bits | cursor | buffer (p : RecordBuffer.Port)
  deriving DecidableEq, Fintype

/-- A staging scan copies the cursor to a field, or advances it from the last address field. -/
inductive Move where
  | stage (j : Fin 5) | advance

/-- Source of the scan. -/
def Move.src : Move → Port
  | .stage _ => .cursor
  | .advance => .buffer (.field 1)

/-- Destination overwritten by the scan. -/
def Move.dst : Move → Port
  | .stage j => .buffer (.field j)
  | .advance => .cursor

def ports (m : Move) : ScanPort → Port
  | .left => m.src
  | .right => .buffer .temp
  | .tmp => .buffer .output
  | .out => m.dst

/-- Word transformations in the two initialization records and the address counter. -/
inductive Op where
  | copy | literal (n : ℕ) | double (phase : Bool) | increment

/-- Numeric interpretation; taking the word residue implements fixed-width arithmetic. -/
def Op.eval (op : Op) (a : ℕ) : ℕ :=
  match op with
  | .copy => a
  | .literal n => n
  | .double p => 2*a+p.toNat
  | .increment => a+1

def normal {A : Type} : Operand.State A → Bool
  | .done _ => true
  | _ => false

def scan {A : Type} [Fintype A] (m : Move) (step : A → Bool → Bool × A) (a : A) :=
  FiniteRoutine.ofStackCode (Operand.code step) (ports m) (.clear a) normal

def delay (prev b : Bool) := (prev, b)
def inc (carry b : Bool) := (b ^^ carry, b && carry)

/-- Fixed named-stack word table. Its number of control states depends only on the operation. -/
def load (m : Move) : Op → FiniteRoutine Port
  | .copy => scan m Operand.copyBit ()
  | .literal n => scan m (Operand.literalBit n) (Fin.last n)
  | .double p => scan m delay p
  | .increment => scan m inc true

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamProbeStage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM RAMTape RAMSerialization

/-- The four words carried by a logical memory probe. -/
inductive Operand where
  | address | tick | before | after
  deriving DecidableEq

instance : Fintype Operand where
  elems := {.address, .tick, .before, .after}
  complete k := by cases k <;> decide

/-- Original inputs, widened copies, the record buffer and a scratch port. -/
inductive Port where
  | operand (k : Operand)
  | lifted (k : Operand)
  | buffer (p : RecordBuffer.Port)
  | temp
  deriving DecidableEq, Fintype

/-- A single read or write half of the probe in the sorting word format. -/
def half {W : ℕ} (z : Operand → Word W) (phase : Bool) : WordRecord W :=
  ⟨if phase then .write else .read, z .address, if phase then z .after else z .before,
   z .tick, Fin.ofNat (2^W) (2*(z .address).val+phase.toNat)⟩

/-- The staged fields have bounded widths, and the widened operands remain available. -/
structure Ready {W : ℕ} (hw : 2 ≤ W) (H : ℕ) (z : Operand → Word W)
    (rs : List (WordRecord W)) (s : Stacks Port) : Prop where
  lifted : ∀ k, s (.lifted k) = BurstRAM.wordBits (z k)
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.buffer)
  fields : ∀ j, (s (.buffer (.field j))).length ≤ W

def source (phase : Bool) : Fin 5 → Operand :=
  ![.address, .address, if phase then .after else .before, .tick, .address]

def operation (phase : Bool) : Fin 5 → TeamTapeInputEmit.Op :=
  ![.literal (if phase then 3 else 2), .copy, .copy, .copy, .double phase]

def ports (k : Operand) : TeamTapeInputEmit.Port → Port
  | .bits => .temp
  | .cursor => .lifted k
  | .buffer p => .buffer p

variable {W H : ℕ} {hw : 2 ≤ W} {z : Operand → Word W}
variable {rs : List (WordRecord W)} {s : Stacks Port} {phase : Bool}

def load (phase : Bool) (j : Fin 5) : FiniteRoutine Port :=
  (TeamTapeInputEmit.load (.stage j) (operation phase j)).onPorts (ports (source phase j))

def stage (phase : Bool) : List (Fin 5) → FiniteRoutine Port
  | [] => .ret
  | j :: js => (load phase j).followedBy (stage phase js)

/-- Stage the five fields of one probe half and append their serialized slot. -/
def emitHalf (phase : Bool) : FiniteRoutine Port :=
  (stage phase (List.finRange 5)).followedBy (RecordBuffer.appendRecord.onPorts Port.buffer)

end TeamProbeEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputEmitRecord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape RAMSerialization
open BurstRAM (wordBits)

/-- Width-limited integer written as one tape word. -/
abbrev word (w a : ℕ) : Word w := Fin.ofNat (2^w) a

/-- Physical read or write half of the initialization of one input bit. -/
def half (w a : ℕ) (b phase : Bool) : WordRecord w :=
  ⟨if phase then .write else .read, word w a, word w (phase && b).toNat, 0,
    word w (2*a+phase.toNat)⟩

/-- The corresponding four-word probe, before expansion into two ordered slots. -/
def probe (w a : ℕ) (b : Bool) : TeamRecords.Record (Word w) :=
  ⟨a, 0, 0, word w b.toNat⟩

/-- Both serialized halves are the physical representation of the time-zero probe. -/
theorem halves_eq_wordPair (w a : ℕ) (b : Bool) (h : 2*a+1 < 2^w) :
    [half w a b false, half w a b true] = TeamTapeSorting.wordPair (probe w a b)
      (show TeamTapeSorting.ProbeFits (probe w a b) from ⟨h, Nat.two_pow_pos w⟩) := by
  simp only [TeamTapeSorting.wordPair, List.cons.injEq, and_true]
  constructor <;> apply WordRecord.record_injective <;>
    simp [WordRecord.ofRecord, WordRecord.record, half, word, probe, TeamRecords.inputRecord, TeamRecords.outputRecord,
      Nat.mod_eq_of_lt (show a < 2^w by omega),
      Nat.mod_eq_of_lt (show 2*a < 2^w by omega), Nat.mod_eq_of_lt h]

/-- The five field computations in their physical serialization order. -/
def fieldOp (phase b : Bool) : Fin 5 → Op :=
  ![.literal (if phase then 3 else 2), .copy, .literal (phase && b).toNat, .literal 0, .double phase]

/-- Between emissions the cursor and unread bits remain in their own ports; staged words
are bounded in length, and the buffer contains precisely the indicated record prefix. -/
structure Ready {w : ℕ} (hw : 2 ≤ w) (H a : ℕ) (bs : List Bool)
    (rs : List (WordRecord w)) (s : Stacks Port) : Prop where
  bits : s .bits = bs
  cursor : s .cursor = BurstRAM.wordBits (word w a)
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.buffer)
  fields : ∀ j, (s (.buffer (.field j))).length ≤ w

variable {w H a : ℕ} {hw : 2 ≤ w} {bs : List Bool} {rs : List (WordRecord w)} {s : Stacks Port}

def stage (phase b : Bool) : List (Fin 5) → FiniteRoutine Port
  | [] => .ret
  | j :: js => (load (.stage j) (fieldOp phase b j)).followedBy (stage phase b js)

/-- Stage a complete five-word slot, then append it to the physical reverse buffer. -/
def emitHalf (phase b : Bool) : FiniteRoutine Port :=
  (stage phase b (List.finRange 5)).followedBy (RecordBuffer.appendRecord.onPorts Port.buffer)

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackListIndex
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {α : Type}
def dropStep : ℕ×List α→ℕ×List α
  | (n,xs)=>if n=0 then (n,xs) else (n-1,xs.tail)
lemma dropStep_iterate (i n : ℕ) (xs : List α) :
    dropStep^[i] (n,xs)=(n-i,xs.drop (min i n)) := by
  induction i generalizing n xs with
  | zero=>simp
  | succ i ih=>
    rw [Function.iterate_succ_apply]
    by_cases hn : n=0
    · subst n;simp [dropStep,ih]
    · obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hn
      simp only [dropStep,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,ih]
      rw [←List.drop_one,List.drop_drop]
      congr 1
      · omega
      · congr 1; omega

namespace Procedure
variable (ea : α→List Bool)
noncomputable def listDrop : Procedure (prodCode Nat.bits (listCode ea)) (listCode ea)
    (fun x=>x.2.drop x.1) := by
  let en:=prodCode Nat.bits (listCode ea)
  let n:=first Nat.bits (listCode ea)
  let xs:=second Nat.bits (listCode ea)
  let pred:=binarySub.comp (n.pair (constant en Nat.bits 1))
  let step:=(conditional (binaryZero.comp n) (identity en)
    (pred.pair ((listTail ea).comp xs))).congrFun (by intro x;rfl)
  have stepType : Procedure en en (dropStep (α:=α)):=
    step.congrFun (by intro x;simp only [Function.comp_apply,decide_eq_true_eq,id_eq,dropStep])
  let rep:=stepType.iterate Polynomial.X (by
    intro k x i _
    rw [dropStep_iterate]
    simp only [en,prodCode,pairBits_length,Polynomial.eval_X]
    have hn:=bits_length_mono (Nat.sub_le x.1 i)
    have hl:=listCode_length_drop_le ea (min i x.1) x.2
    omega)
  let times:=(length.precompose (listCode ea)).comp xs
  exact (xs.comp (rep.comp (times.pair (identity en)))).congrFun (by
    intro x
    change (dropStep^[(listCode ea x.2).length] x).2=x.2.drop x.1
    rw [dropStep_iterate]
    by_cases h:x.1≤(listCode ea x.2).length
    · rw [Nat.min_eq_right h]
    · have hlen:=list_length_le_code ea x.2
      rw [Nat.min_eq_left (by omega),List.drop_eq_nil_of_le (by omega),List.drop_eq_nil_of_le (by omega)])
noncomputable def listGet (d : α) : Procedure (prodCode Nat.bits (listCode ea)) ea
    (fun x=>(x.2.drop x.1).headD d) := (listHead ea d).comp (listDrop ea)
end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackOptions
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram
variable {α β : Type}

namespace Procedure
variable {ea : α→List Bool} {eb : β→List Bool}

noncomputable def binaryEq : Procedure (prodCode Nat.bits Nat.bits) boolCode
    (fun x=>decide (x.1=x.2)) := by
  let swap:=(second Nat.bits Nat.bits).pair (first Nat.bits Nat.bits)
  exact (boolAnd.comp (binaryLe.pair (binaryLe.comp swap))).congrFun
    (by intro x;apply Bool.eq_iff_iff.mpr;simp only [Function.comp_apply,Bool.and_eq_true,decide_eq_true_eq];omega)

end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.QuantumFactoring.BitStackBoundedUnary
section

namespace OAI

section

namespace ExactQuantumFactoring.BitStackProgram

def unaryDecodeStep (s : ℕ×ℕ) : ℕ×ℕ := if s.1=0 then s else (s.1-1,s.2+1)
lemma unaryDecodeStep_iterate (k : ℕ) (s : ℕ×ℕ) :
    (unaryDecodeStep^[k]) s=(s.1-k,s.2+min k s.1) := by
  induction k generalizing s with
  | zero=>simp
  | succ k ih=>
    rw [Function.iterate_succ_apply,ih]
    unfold unaryDecodeStep
    split
    · rename_i hz
      apply Prod.ext <;> dsimp only <;> omega
    · rename_i hz
      apply Prod.ext <;> dsimp only <;> omega
namespace Procedure
noncomputable def unaryDecodeStepP : Procedure (prodCode Nat.bits unaryCode) (prodCode Nat.bits unaryCode)
    unaryDecodeStep := by
  let x:=first Nat.bits unaryCode
  let y:=second Nat.bits unaryCode
  let next:=(binarySub.comp (x.pair (Procedure.constant _ Nat.bits 1))).pair (unarySuccessor.comp y)
  exact (conditional (binaryZero.comp x) (identity _) next).congrFun (by
    intro s;unfold unaryDecodeStep;split <;> simp_all)
noncomputable def clippedUnary : Procedure (prodCode unaryCode Nat.bits) unaryCode (fun x=>min x.1 x.2) := by
  let rep:=unaryDecodeStepP.iterate Polynomial.X (by
    intro n s i hi
    rw [unaryDecodeStep_iterate]
    have hbits:=bits_length_mono (Nat.sub_le s.1 i)
    simp only [prodCode,pairBits_length,unaryCode,List.length_replicate,Polynomial.eval_X]
    omega)
  let inp:=(first unaryCode Nat.bits).pair
    ((second unaryCode Nat.bits).pair (Procedure.constant _ unaryCode 0))
  exact ((second Nat.bits unaryCode).comp (rep.comp inp)).congrFun (by
    intro x;dsimp only [Function.comp_def];rw [unaryDecodeStep_iterate];simp)

end Procedure
end ExactQuantumFactoring.BitStackProgram

end

end OAI

end

-- OAI.Computability.BorderVNP.TeamClockedProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamClocked

open VPVNP.RAMTape VPVNP.UniversalMachine StackCompiler Filter

/-- Separate original validator stacks, unary arithmetic stacks, and input-reader scratch. -/
inductive Port (K : Type) where
  | user (p : K)
  | tally (p : SiteFuel.Port)
  | reader (p : InputPort)
  deriving DecidableEq, Fintype

variable {K Q : Type} [DecidableEq K]

def readerPort (input : K) : InputPort → Port K
  | .input => .user input
  | .size => .tally .length
  | p => .reader p

def guardPort : (K ⊕ Unit) → Port K
  | .inl p => .user p
  | .inr _ => .tally .fuel

/-- Fixed length measurement and unary power routine preceding the validator. -/
def startup (input : K) (u : ℕ) : FiniteRoutine (Port K) :=
  ((FiniteRoutine.ofRoutine InputReader.lengthRoutine).onPorts (readerPort input)).followedBy
    ((FiniteRoutine.ofRoutine (SiteFuel.program u).code).onPorts Port.tally)

/-- Exact number of stack instructions used to construct the clock from the input. -/
def prepSteps (u n : ℕ) : ℕ := 5*n + 2 + (SiteFuel.program u).work (SiteFuel.initial n 0 0)

def prepared (input : K) (u : ℕ) (raw : Word) : Stacks (Port K) :=
  Function.update (Function.update (labeledInput (Port.user input) raw) (.tally .length)
    (List.replicate raw.length true)) (.tally .fuel) (List.replicate (raw.length^u) true)

/-- The measured-clock control starts in its deterministic prefix and then follows the
original branching validator, consuming one guard bit per original instruction. -/
def code (input : K) (u : ℕ) (src : StackCode K Q) (start : Q) :
    StackCode (Port K) ((startup input u).State ⊕ TeamGuard.Phase Q)
  | .inl q => ((startup input u).body.code q).rename id
      (Option.elim · (.inr (.check start)) Sum.inl)
  | .inr q => (TeamGuard.code src q).rename guardPort Sum.inr

/-- The sign is read only at the validator's own accepting instruction. -/
def negative (input : K) (u : ℕ) (neg : Q → Bool) : (startup input u).State ⊕ TeamGuard.Phase Q → Bool :=
  Sum.elim (fun _ => false) (TeamGuard.negative neg)

variable [Fintype K] [Fintype Q]

/-- Literal signed universal program that measures its own input and clocks the validator. -/
noncomputable def machine (input : K) (u : ℕ) (src : StackCode K Q) (neg : Q → Bool) (start : Q) : Program :=
  TeamStack.machine (labeledCode (Port.user input) (code input u src start)) (negative input u neg)
    (.inl (startup input u).body.entry)

end TeamClocked

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteOutputStack
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape VPVNP.UniversalMachine
open scoped BigOperators

variable {K Q F : Type*} [DecidableEq K] [Field F]

/-- Field-valued accepting leaves of the bounded stack computation. -/
def paths (c : StackCode K Q) (weight : Q → F) : ℕ → Q → Stacks K → F
  | 0, _, _ => 0
  | t+1, q, s => match c q with
    | .push k b r => paths c weight t r (Function.update s k (b :: s k))
    | .pop k f => paths c weight t (f (s k).head?) (Function.update s k (s k).tail)
    | .goto r => paths c weight t r s
    | .choose l r => paths c weight t l s + paths c weight t r s
    | .halt b => if b then weight q else 0

def count (c : StackCode K Q) (test : Q → Bool) : ℕ → Q → Stacks K → ℕ
  | 0, _, _ => 0
  | t+1, q, s => match c q with
    | .push k b r => count c test t r (Function.update s k (b :: s k))
    | .pop k f => count c test t (f (s k).head?) (Function.update s k (s k).tail)
    | .goto r => count c test t r s
    | .choose l r => count c test t l s + count c test t r s
    | .halt b => (b && test q).toNat

variable {Port State : Type} [DecidableEq Port]

/-- Clock machinery returns zero at all its own states. The accepting source label
carries the original field weight. -/
def clockWeight (input : Port) (u : ℕ) (w : State → F) :
    (TeamClocked.startup input u).State ⊕ TeamGuard.Phase State → F
  | .inr (.execute q) => w q
  | _ => 0

end FieldStack

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateFragment
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateFragment

open VPVNP.RAMTape TeamPrivateTape

variable {K R : Type} {Q : Type*} {d : ℕ}

/-- A path with its exact list of binary choices. Its natural index counts continuing
transitions, and the result records the sign on the terminal (or zero on rejection). -/
inductive Run (P : Table Q d) : ℕ → Q → (Fin d → Track) → List Bool → Option Bool →
    (Fin d → Track) → Prop
  | stop {q t accept neg} (h : P q (heads t) = .halt accept neg) :
    Run P 0 q t [] (if accept then some neg else none) t
  | one {q t c n bs out u} (h : P q (heads t) = .one c) (rest : Run P n c.next (c.apply t) bs out u) :
    Run P (n+1) q t bs out u
  | two {q t l r n bs out u} (b : Bool) (h : P q (heads t) = .two l r)
    (rest : let c := if b then r else l; Run P n c.next (c.apply t) bs out u) :
    Run P (n+1) q t (b :: bs) out u

/-- An auxiliary deterministic replay of a stack code on a supplied list of choice bits.
Ordinary instructions preserve the entire list and a binary row consumes its head. -/
def replay (C : StackCode K R) : StackCode K (R × List Bool)
  | (q, bs) => match C q with
    | .choose l r => match bs with
      | [] => .halt false
      | b :: tail => .goto ((if b then r else l), tail)
    | op => op.rename id (fun q' => (q', bs))

/-- Named fragment labels, including separate cleanup controls for the three possible returns. -/
abbrev Label (Q : Type*) (d : ℕ) := State Q d ⊕ (Option Bool × (TeamPrivateCleanup.all (Port d)).State)

/-- Install the private code at caller labels. Every halt first jumps into cleanup and
resumes at the caller's continuation for that sign. -/
noncomputable def rows (P : Table Q d) (ports : Port d → K) (label : Label Q d → R)
    (resume : Option Bool → R) : Label Q d → StackOp K R
  | .inl q => match code P q with
    | .halt accept => .goto (label (.inr (if accept then some (negative P q) else none,
        (TeamPrivateCleanup.all (Port d)).body.entry)))
    | op => op.rename ports (label ∘ Sum.inl)
  | .inr (out, z) => ((TeamPrivateCleanup.all (Port d)).body.code z).rename ports
      (fun next => next.elim (resume out) (fun z' => label (.inr (out, z'))))

/-- Entry label of the installed routine with the prescribed initial scanned symbols. -/
def entry (label : Label Q d → R) (start : Q) (t : Fin d → Track) : R :=
  label (.inl (.ready start (heads t)))

end TeamPrivateFragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordISA
section

namespace OAI
namespace Computability
namespace VPVNP

namespace TapeWord

open RAMTape BurstRAM BurstRAM.PrivateRAM

/-- Place the two operand bit strings on their ports and initialize scratch
ports to empty stacks. -/
def operandStacks {K : Type*} [DecidableEq K] (lhs rhs : K) (x y : List Bool) : Stacks K :=
  fun i => if i = lhs then x else if i = rhs then y else []

/-- The finite control table of a binary word routine and its call contract. -/
structure Kernel (op : BinaryOp) where
  /-- Finite type of local bit stacks used by the selected binary word kernel. -/
  K : Type
  /-- Finite control states of the binary word kernel, fixed independently of the operand
  width. -/
  Q : Type
  [decK : DecidableEq K]
  [finK : Fintype K]
  [decQ : DecidableEq Q]
  [finQ : Fintype Q]
  /-- Inject each kernel stack into one of the twelve reserved arithmetic stack positions. -/
  index : K → Fin 12
  index_injective : Function.Injective index
  /-- Local stack initially holding the first operand's little-endian bits. -/
  lhs : K
  /-- Distinct local stack initially holding the second operand's little-endian bits. -/
  rhs : K
  /-- Stack containing the fixed-width opcode result at an accepting return. -/
  out : K
  lhs_ne_rhs : lhs ≠ rhs
  /-- Initial control state for invoking the kernel on its two operand stacks. -/
  entry : Q
  /-- Bit-stack instructions implementing the selected binary operation at every word width. -/
  code : StackCode K Q
  run : ∀ {w : ℕ} (x y : Word w), ∃ (steps : ℕ) (exit : Q) (final : Stacks K),
    steps ≤ 40 * (w + 1)^2 ∧
    StackRuns code steps entry (operandStacks lhs rhs (wordBits x) (wordBits y)) exit final ∧
    code exit = .halt true ∧ final out = wordBits (op.eval x y) ∧ ∀ i, (final i).length ≤ w

attribute [instance] Kernel.decK Kernel.finK Kernel.decQ Kernel.finQ

/-- A successful subroutine halt serves as the caller's return boundary. -/
def Kernel.accepts {op : BinaryOp} (k : Kernel op) (q : k.Q) : Bool :=
  match k.code q with
  | .halt true => true
  | _ => false

def scanIndex : ScanPort → Fin 12
  | .left => 0
  | .right => 1
  | .tmp => 2
  | .out => 3

def scanKernel (op : ScanOp) : Kernel op.opcode where
  K := ScanPort
  Q := ScanState
  index := scanIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [scanIndex]
  lhs := .left
  rhs := .right
  out := .out
  lhs_ne_rhs := by decide
  entry := .left false
  code := scanCode op.step
  run := by
    intro w x y
    refine ⟨5 * w + 2, .done (scan op.step false (wordBits x) (wordBits y)).2,
      scanStacks [] [] [] (wordBits (op.opcode.eval x y)), ?_, ?_, rfl, rfl, ?_⟩
    · ring_nf; omega
    · convert op.word_run x y using 1
      funext i; cases i <;> rfl
    · intro i; cases i <;> simp [scanStacks]

def mulIndex : Mul.Reg → Fin 12
  | .multiplicand => 0
  | .multiplier => 1
  | .accumulator => 2
  | .shifted => 3
  | .sum => 4

def mulKernel : Kernel .mul where
  K := Mul.Reg
  Q := Mul.State
  index := mulIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [mulIndex]
  lhs := .multiplicand
  rhs := .multiplier
  out := .accumulator
  lhs_ne_rhs := by decide
  entry := .init
  code := Mul.code
  run := by
    intro w x y
    refine ⟨8 * w ^ 2 + 9 * w + 4, .done,
      Mul.store [] [] (wordBits (BinaryOp.mul.eval x y)) [] [], ?_, ?_, rfl, rfl, ?_⟩
    · ring_nf; omega
    · convert Mul.multiply_word_run x y using 1
      funext i; cases i <;> rfl
    · intro i; cases i <;> simp [Mul.store]

def divisionIndex : DivisionStack.Port → Fin 12
  | .input => 0
  | .feed => 1
  | .divisor => 2
  | .remainder => 3
  | .quotient => 4
  | .saved => 5
  | .original => 6
  | .difference => 7

def divisionKernel (quot : Bool) : Kernel (if quot then .div else .mod) where
  K := DivisionStack.Port
  Q := DivisionStack.State
  index := divisionIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [divisionIndex]
  lhs := .input
  rhs := .divisor
  out := if quot then .quotient else .remainder
  lhs_ne_rhs := by decide
  entry := .reverseInput
  code := DivisionStack.code
  run := by
    intro w x y
    let final : DivisionStack.Data := ⟨[], [], wordBits y, wordBits (BinaryOp.mod.eval x y),
      wordBits (BinaryOp.div.eval x y), [], [], []⟩
    refine ⟨DivisionStack.ticks (wordBits x) (wordBits y), .done, final.stacks,
      ?_, ?_, rfl, ?_, ?_⟩
    · have h := DivisionStack.ticks_le (x := wordBits x) (d := wordBits y) (by simp)
      rw [length_wordBits] at h
      omega
    · convert DivisionStack.divideWordRun x y using 1
      funext i; cases i <;> rfl
    · cases quot <;> rfl
    · intro i; cases i <;> simp [final, DivisionStack.Data.stacks]

def shiftIndex : Shift.Reg → Fin 12
  | .amount => 0
  | .data => 1
  | .temp => 2
  | .output => 3
  | .scratch => 4

def shiftKernel (left : Bool) : Kernel (if left then .shiftLeft else .shiftRight) where
  K := Shift.Reg
  Q := Shift.State
  index := shiftIndex
  index_injective := by intro i j h; cases i <;> cases j <;> simp_all [shiftIndex]
  lhs := if left then .temp else .data
  rhs := .amount
  out := if left then .temp else .output
  lhs_ne_rhs := by cases left <;> decide
  entry := .start
  code := Shift.code left
  run := by
    intro w x y
    obtain ⟨steps, bound, run⟩ := Shift.shift_run left x y
    refine ⟨steps, .done, Shift.output left (wordBits ((if left then BinaryOp.shiftLeft else
      BinaryOp.shiftRight).eval x y)), bound, ?_, rfl, ?_, ?_⟩
    · convert run using 1
      funext i
      cases left <;> cases i <;> rfl
    · cases left <;> rfl
    · intro i
      cases left <;> cases i <;> simp [Shift.output, Shift.store]

/-- Select the fixed finite bit-stack implementation of a word RAM opcode. -/
def wordKernel : (op : BinaryOp) → Kernel op
  | .add => scanKernel .add
  | .sub => scanKernel .sub
  | .bitAnd => scanKernel .bitAnd
  | .bitOr => scanKernel .bitOr
  | .bitXor => scanKernel .bitXor
  | .mul => mulKernel
  | .div => divisionKernel true
  | .mod => divisionKernel false
  | .shiftLeft => shiftKernel true
  | .shiftRight => shiftKernel false

end TapeWord

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeWordISAStage
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.ISA

open TapeWord BurstRAM PrivateRAM

variable {r k w : ℕ} {op : BinaryOp}

/-- Map a local arithmetic stack to its reserved work port in the simulated instruction
machine. -/
def kernelPort (routine : Kernel op) (i : routine.K) : Port r k :=
  .work ((routine.index i).castLE (by decide))

/-- Execute the binary opcode's fixed stack program on the designated arithmetic work ports. -/
def arithmeticKernel (op : BinaryOp) : FiniteRoutine (Port r k) :=
  let routine := wordKernel op
  .ofStackCode routine.code (kernelPort routine) routine.entry routine.accepts

/-- All sixteen scratch ports cleared before control returns from the simulated instruction. -/
def workPorts (r k : ℕ) : List (Port r k) := List.ofFn (Port.work : Fin 16 → Port r k)

/-- A finite routine whose entry and control depend only on the opcode and
three register indices. Word width affects only the stack contents. -/
def binary (op : BinaryOp) (dst lhs rhs : Fin r) : FiniteRoutine (Port r k) :=
  let routine := wordKernel op
  let stageL := loadOperand (.reg lhs) (kernelPort routine routine.lhs)
  let stageR := loadOperand (.reg rhs) (kernelPort routine routine.rhs)
  let result := loadOperand (kernelPort routine routine.out) (.reg dst)
  ((((stageL.followedBy stageR).followedBy (arithmeticKernel op)).followedBy result).followedBy
    (clearList (workPorts r k)))

end RAMTape.ISA

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapePublicExprArithmetic
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.PublicExprMachine

open BurstRAM PrivateRAM LiveProgram

/-- Represent a natural number as a word by reduction modulo two to the word width. -/
abbrev packed (w n : ℕ) : Word w := Fin.ofNat (2^w) n

theorem packed_val {w n : ℕ} (h : n < 2^w) : (packed w n).val = n := Nat.mod_eq_of_lt h

variable {r k w : ℕ}

/-- Compare unsigned operands and return zero on underflow, otherwise compute their word
difference. -/
def subtract (dst a b : Fin r) : FiniteRoutine (ISA.Port r k) :=
  (ISA.compareRegs .lt a b).followedBy (.ofRoutine (Routine.popCase (.work 0) (Routine.halt false)
    (ISA.binary .sub dst a b).body (ISA.loadLiteral 0 dst).body))

/-- Binary operations of the public expression language, namely addition, truncated
subtraction, and multiplication. -/
inductive Arithmetic where | add | sub | mul
  deriving DecidableEq

/-- Interpret the binary operation on natural numbers, with subtraction truncated at zero. -/
def Arithmetic.eval : Arithmetic → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- Compile the binary operation to a word routine, using an unsigned comparison for truncated
subtraction. -/
def Arithmetic.code (op : Arithmetic) (dst a b : Fin r) : FiniteRoutine (ISA.Port r k) :=
  match op with
  | .add => ISA.binary .add dst a b
  | .sub => subtract dst a b
  | .mul => ISA.binary .mul dst a b

end RAMTape.PublicExprMachine

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamProbeEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP BurstRAM RAMTape RAMSerialization

variable {w H : ℕ}

/-- Companion-paper record prescribed by the four current RAM registers. -/
def probe (z : Operand → Word w) : TeamRecords.Record (Word w) :=
  ⟨(z .address).val, (z .tick).val, z .before, z .after⟩

/-- Extra width gives an unused phase bit at both ends of the whole address space. -/
theorem probeFits (z : Operand → Word w) : TeamTapeSorting.ProbeFits (widenRecord (probe z)) :=
  probeFits_widenRecord (probe z) (z .address).isLt (z .tick).isLt

def widenedBank (ks : List Operand) (z : Operand → Word w) (s : Stacks Port) : Stacks Port
  | .lifted i => if i ∈ ks then BurstRAM.wordBits (widen (z i)) else s (.lifted i)
  | k => s k

def operands : List Operand := [.address, .tick, .before, .after]

/-- One reusable fixed stack table. Scratch copies from the last probe may still be present. -/
def program : FiniteRoutine Port :=
  (extendAll .temp Port.operand Port.lifted operands).followedBy
    ((emitHalf false).followedBy (emitHalf true))

/-- Interface at the four arbitrary word operands and the current physical sorter buffer. -/
structure Staged (hw : 2 ≤ w+1) (H : ℕ) (z : Operand → Word w)
    (rs : List (WordRecord (w+1))) (s : Stacks Port) : Prop where
  operands : ∀ k, s (.operand k) = BurstRAM.wordBits (z k)
  scratch : s .temp = []
  work : ∀ k, (s (.lifted k)).length ≤ w+1
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.buffer)
  fields : ∀ j, (s (.buffer (.field j))).length ≤ w+1

end TeamProbeEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamPrivateCompiler
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCompiler

open VPVNP.RAMTape TeamPrivateTape

variable {Q Γ : Type} {m g : ℕ}

/-- The complete private control, with disjoint loader, machine and signed return states. -/
inductive Control (Q : Type) (m g : ℕ) where
  | load (q : TeamPrivateInput.State g)
  | run (q : TeamPrivateFragment.Label Q (m*g))
  | result (sign : Option Bool)

noncomputable instance [Fintype Q] : Fintype (Control Q m g) := derive_fintype% _

def launch (start : Q) (bits : Fin (m*g) → Bool) : Control Q m g :=
  .run (.inl (.ready start bits))

/-- A concrete fixed finite-control table for any private symbol-tape routine. -/
noncomputable def code (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m)
    (P : TapeTable Q Γ m) (start : Q) : StackCode (TeamPrivateInput.NativePort m g) (Control Q m g)
  | .load q => ((TeamPrivateInput.code (fun b => a.bits (digit b))) q).rename (TeamPrivateInput.ports i)
      (TeamPrivateInput.withHead a digit i Control.load (launch start))
  | .run q => TeamPrivateFragment.rows (trackTable a P) Sum.inr Control.run Control.result q
  | .result sign => .halt sign.isSome

end TeamPrivateCompiler

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortOneStageModel
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortOneStage

open BurstRAM RAMSort RAMBoundary Boundary

variable {h d w : ℕ}

/-- The next two physical blocks precede the remaining stream at a cross-site layer. -/
def stream (s : Stage (h+d)) (send recv : Wires h (RawSlot w)) (tail : List Bool) : List Bool :=
  if s.stride < h then tail else blockBytes (List.ofFn send) ++ (blockBytes (List.ofFn recv) ++ tail)

/-- A common bound for all stages, covering split, row visits, and block reversal. -/
def budget (h d w : ℕ) :=
  6*h+8 + SortBoundary.splitCost (2^h) w + 8192*(2^h+1)^2*(h+d+w+1) + 3*(2^h*(5*w)) + 2

end RAMTape.SortOneStage

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortClock
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortStages

open BurstRAM Filter

/-- Includes every phase update, row scan, split and array reversal. -/
def ticks (h d w : ℕ) :=
  (h+d)*((SortOneStage.budget h d w+6)*(h+d)+5)+1

end RAMTape.SortStages

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP RAMTape InputReader

/-- After the two public counters have been decoded, separate the whole RAM initialization
stream and the interior routing bits. Finally scan the remaining input as zero padding. -/
def cutData : FiniteRoutine Port :=
  (((FiniteRoutine.ofRoutine (InputReader.readField .header)).followedBy
    (FiniteRoutine.ofRoutine (InputReader.readField .incident))).followedBy
    (FiniteRoutine.ofRoutine InputReader.padding)).onPorts Port.cut

/-- Complete tape splitter, including the physical copy and public parameter reads. -/
def program : FiniteRoutine Port := header.followedBy cutData

/-- Final stacks keep the complete initialized data and the separate routing input, in their
original orders, as well as the peek parser's saved machine prefix and suffix. -/
def loaded (savedPrefix suffix data routing : List Bool) : Stacks Port
  | .peek .prefix => savedPrefix
  | .peek .input => suffix
  | .cut .header => data
  | .cut .incident => routing
  | _ => []

/-- Physical field order inside a processor's initialized RAM segment. Each exterior
field retains its own bit order; the last list gives the optional extra pins. -/
def inputData (literal : List Bool) (exterior : List (List Bool)) (pins : List Bool) : List Bool :=
  literal ++ exterior.flatten ++ pins

end TeamTapeInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputEmit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit

open VPVNP BurstRAM RAMTape RAMSerialization

/-- All time-zero probes supplied by this input segment. -/
def probes (w : ℕ) : ℕ → List Bool → List (TeamRecords.Record (Word w))
  | _, [] => []
  | a, b :: bs => probe w a b :: probes w (a+1) bs

/-- Canonical read/write halves in the order emitted. -/
def records (w : ℕ) : ℕ → List Bool → List (WordRecord w)
  | _, [] => []
  | a, b :: bs => half w a b false :: half w a b true :: records w (a+1) bs

/-- Reading back the emitted words recovers exactly the expanded input-initialization
probes at successive addresses. -/
theorem records_decode {w a : ℕ} (bs : List Bool) (hf : 2*(a+bs.length) ≤ 2^w) :
    (records w a bs).map WordRecord.record = (probes w a bs).flatMap TeamRecords.pair := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hf
    have ha : 2*a+1 < 2^w := by omega
    have hp := TeamTapeSorting.wordPair_decode (probe w a b) ⟨ha, Nat.two_pow_pos w⟩
    rw [← halves_eq_wordPair w a b ha] at hp
    have rest := ih (a := a+1) (by omega)
    simpa only [records, probes, List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append] using congrArg₂ (fun l r : List _ => l ++ r) hp rest

@[simp] theorem length_records (w a : ℕ) (bs : List Bool) :
    (records w a bs).length = 2*bs.length := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih => simp only [records, List.length_cons, ih]; omega

def step (b : Bool) : FiniteRoutine Port :=
  ((emitHalf false b).followedBy (emitHalf true b)).followedBy (load .advance .increment)

/-- Finite control independent of word width, starting address, and input length. -/
def program : FiniteRoutine Port := .ofRoutine
  (Routine.popLoop Port.bits (fun _ => true) (step false).body (step true).body)

/-- Time allowed for the two staged emissions, one increment, and one input pop per bit. -/
def budget (w count : ℕ) : ℕ := count*(138*w+60)+1

variable {w H a : ℕ} {hw : 2 ≤ w} {bs : List Bool} {rs : List (WordRecord w)} {s : Stacks Port}

end TeamTapeInputEmit

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputLayout
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP BurstRAM RAMTape RAMSerialization

/-- Public lengths occupy a fixed compact binary width determined by the processor input length. -/
def digits (n m : ℕ) : List Bool :=
  BurstRAM.wordBits (Fin.ofNat (2^(Nat.clog 2 (n+1))) m)

/-- Bit count including both delimiters in the pinned compact length fields. -/
theorem length_parameters (n m i : ℕ) :
    (parameters (digits n m) (digits n i)).length = 4*Nat.clog 2 (n+1)+2 := by
  simp [parameters, digits, Evaluator.InputBank.length_fieldBits]
  omega

/-- Processor ports for the input parser and the physical record emitter. -/
abbrev InitPort := Port ⊕ TeamTapeInputEmit.Port

/-- The emitter consumes the actual extracted header. Its other ports hold the staged
address cursor and the growing physical sorting buffer. -/
def emitPort : TeamTapeInputEmit.Port → InitPort
  | .bits => .inl (.cut .header)
  | k => .inr k

end TeamTapeInput

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeInputEmitSetup
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit.Setup

open VPVNP BurstRAM RAMTape

/-- Public data and named ports of the emitter. -/
inductive Port where
  | start | bucket | emit (p : TeamTapeInputEmit.Port)
  deriving DecidableEq, Fintype

abbrev scratch := Port.emit (.buffer .temp)
abbrev zeros := Port.emit (.buffer .zeros)
abbrev remaining := Port.emit (.buffer .remaining)

def copyCursor := SuccessorFields.prependCopy Port.start (.emit .cursor) scratch
def zeroWord := WordCopy.mapWord scratch zeros (fun _ => false) .start
def addSlots := WordCopy.mapWord scratch remaining (fun _ => true) .bucket

def slotCopies : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => addSlots.followedBy (slotCopies k)

/-- Copy the starting address, form the zero word and install four free slots per
unit of the public capacity. -/
def setup : FiniteRoutine Port :=
  (copyCursor.followedBy zeroWord).followedBy (slotCopies 4)

/-- Initial public parameters and input bits, with empty scratch and record storage. -/
def input (w H a : ℕ) (bs : List Bool) : Stacks Port
  | .start => wordBits (word w a)
  | .bucket => List.replicate H true
  | .emit .bits => bs
  | _ => []

/-- Public parameters preserved, cursor and empty record buffer installed. -/
def prepared (w H a : ℕ) (bs : List Bool) : Stacks Port
  | .emit .cursor => wordBits (word w a)
  | .emit (.buffer .zeros) => List.replicate w false
  | .emit (.buffer .remaining) => List.replicate (4*H) true
  | p => input w H a bs p

end TeamTapeInputEmit.Setup

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Replay

open VPVNP.RAMTape TeamPrivateFragment
open scoped BigOperators

variable {K Q : Type} [DecidableEq K]

def prepend (b : Bool) : (List Bool × Bool) ↪ List Bool × Bool where
  toFun p := (b :: p.1,p.2)
  inj' := by rintro ⟨x,s⟩ ⟨y,t⟩ h; simpa using h

theorem mem_branch (b c : Bool) (bs : List Bool) (z : Bool) (l : Finset (List Bool × Bool)) :
    (c::bs,z) ∈ l.map (prepend b) ↔ b = c ∧ (bs,z) ∈ l := by
  constructor
  · intro h; obtain ⟨⟨x,y⟩,hm,eq⟩ := Finset.mem_map.mp h
    simp [prepend] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    exact ⟨rfl,hm⟩
  · rintro ⟨rfl,h⟩; exact Finset.mem_map.mpr ⟨(bs,z),h,rfl⟩

theorem nil_not_branch (b z : Bool) (l : Finset (List Bool × Bool)) :
    ([],z) ∉ l.map (prepend b) := by
  intro h; obtain ⟨⟨xs,s⟩,_,eq⟩ := Finset.mem_map.mp h
  change (b :: xs,s) = ([],z) at eq
  simp at eq

/-- All actual accepting leaves at this clock, retaining each branch's consumed bit list
and the negative flag of its terminal control state. -/
def leaves (C : StackCode K Q) (negative : Q → Bool) : ℕ → Q → Stacks K → Finset (List Bool × Bool)
  | 0, _, _ => ∅
  | n+1, q, s => match C q with
    | .push i b u => leaves C negative n u (Function.update s i (b::s i))
    | .pop i f => leaves C negative n (f (s i).head?) (Function.update s i (s i).tail)
    | .goto u => leaves C negative n u s
    | .choose low high => (leaves C negative n low s).map (prepend false) ∪
        (leaves C negative n high s).map (prepend true)
    | .halt ok => if ok then {([],negative q)} else ∅

def signAt (negative : Q → Bool) (q : Q × List Bool) : Option Bool :=
  if q.2.isEmpty then some (negative q.1) else none

theorem mem_iff_observe (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q) (s : Stacks K)
    (bs : List Bool) (z : Bool) :
    (bs,z) ∈ leaves C negative t q s ↔ observe (replay C) (signAt negative) t (q,bs) s = some z := by
  induction t generalizing q s bs with
  | zero => simp [leaves,observe]
  | succ n ih =>
    cases op : C q with
    | choose low high =>
      cases bs with
      | nil =>
        simp only [leaves,op,Finset.mem_union,nil_not_branch,false_or,observe,replay]
        simp
      | cons b bs =>
        simp only [leaves,op,Finset.mem_union,mem_branch,observe,replay]
        cases b <;> simp [ih]
    | halt ok => cases ok <;> cases bs <;> simp [leaves,op,observe,replay,signAt,eq_comm]
    | _ => simp [leaves,op,observe,replay,Function.comp_def,ih]

/-- Membership is equivalent to a literal deterministic replay consuming exactly this
choice string and reaching the indicated sign at an accepting control, before timeout. -/
theorem mem_leaves_iff (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) (z : Bool) :
    (bs,z) ∈ leaves C negative t q s ↔ ∃ m < t, ∃ u out,
      StackRuns (replay C) m (q,bs) s (u,[]) out ∧ C u = .halt true ∧ negative u = z := by
  rw [mem_iff_observe,observe_iff]
  constructor
  · rintro ⟨m,hm,⟨u,tail⟩,out,run,hr,hz⟩
    cases tail with
    | cons b bs => simp [signAt] at hz
    | nil =>
      have hneg : negative u = z := by simpa [signAt] using hz
      have hsrc : C u = .halt true := by
        cases h : C u <;> simp [replay,h] at hr ⊢
        exact hr
      exact ⟨m,hm,u,out,run,hsrc,hneg⟩
  · rintro ⟨m,hm,u,out,run,hr,hz⟩
    exact ⟨m,hm,(u,[]),out,run,by simp [replay,hr],by simp [signAt,hz]⟩

/-- No consumed tape has two accepting terminal signs. -/
theorem sign_unique (C : StackCode K Q) (negative : Q → Bool) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) {x y : Bool} (hx : (bs,x) ∈ leaves C negative t q s)
    (hy : (bs,y) ∈ leaves C negative t q s) : x = y :=
  Option.some.inj (((mem_iff_observe ..).mp hx).symm.trans ((mem_iff_observe ..).mp hy))

end TeamContraction.Replay

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamContractionNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape UniversalMachine Filter
open scoped BigOperators Classical

variable {R r t d link inner n : ℕ} {Edge : Type} {K Q : Type}
variable [DecidableEq K] [Fintype K] [Fintype Q]

/-- Finite family of local replay leaves, indexed by each processor's own consumed
choices and terminal sign for the specified interior links. -/
def physicalLeaves (G : Wiring R r t d link inner n Edge) (input : K) (C : StackCode K Q)
    (negative : Q → Bool) (start : Q) (u : ℕ) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (team : Fin (R+1)) (j : Fin r) :=
  Replay.leaves C negative (n^u) start (StackCompiler.labeledInput input (G.input pin ext int team j))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteTeamReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldReplay

open VPVNP.RAMTape TeamPrivateFragment
open scoped BigOperators

variable {K Q : Type} [DecidableEq K] {F : Type*}

def consChoice {V : Type*} (b : Bool) : (List Bool × V) ↪ List Bool × V where
  toFun z := (b :: z.1, z.2)
  inj' := by rintro ⟨xs,u⟩ ⟨ys,v⟩ eq; simpa using eq

theorem disjoint_prefix {V : Type*} (lo hi : Finset (List Bool × V)) :
    Disjoint (lo.map (consChoice false)) (hi.map (consChoice true)) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  obtain ⟨⟨xs,u⟩,_,rfl⟩ := Finset.mem_map.mp hp
  obtain ⟨⟨ys,v⟩,_,eq⟩ := Finset.mem_map.mp hq
  change (true :: ys,v) = (false :: xs,u) at eq
  simp at eq

theorem mem_prefix {V : Type*} (b : Bool) (bs : List Bool) (v : V)
    (l : Finset (List Bool × V)) :
    (bs,v) ∈ l.map (consChoice b) ↔ ∃ tail, bs = b :: tail ∧ (tail,v) ∈ l := by
  constructor
  · intro h
    obtain ⟨⟨ys,u⟩,hu,he⟩ := Finset.mem_map.mp h
    change (b :: ys,u) = (bs,v) at he
    cases he
    exact ⟨ys,rfl,hu⟩
  · rintro ⟨tail,rfl,h⟩
    exact Finset.mem_map.mpr ⟨(tail,v),h,rfl⟩

/-- Exact choice strings paired with their field output, up to the given tick bound.
The leading choice bit keeps the child dictionaries disjoint. -/
def leaves (C : StackCode K Q) (w : Q → F) : ℕ → Q → Stacks K → Finset (List Bool × F)
  | 0, _, _ => ∅
  | n+1, q, s => match C q with
    | .push i b u => leaves C w n u (Function.update s i (b :: s i))
    | .pop i f => leaves C w n (f (s i).head?) (Function.update s i (s i).tail)
    | .goto u => leaves C w n u s
    | .choose l h => (leaves C w n l s).map (consChoice false) |>.disjUnion
        ((leaves C w n h s).map (consChoice true)) (disjoint_prefix ..)
    | .halt ok => if ok then {([],w q)} else ∅

theorem mem_test_iff [DecidableEq F] (C : StackCode K Q) (w : Q → F)
    (t : ℕ) (q : Q) (s : Stacks K) (bs : List Bool) (v : F) :
    (bs,v) ∈ leaves C w t q s ↔
      (bs,true) ∈ TeamContraction.Replay.leaves C (fun u => decide (w u = v)) t q s := by
  induction t generalizing q s bs with
  | zero => simp [leaves,TeamContraction.Replay.leaves]
  | succ t ih =>
    cases op : C q with
    | choose l h =>
      let check := fun u => decide (w u = v)
      rw [leaves,TeamContraction.Replay.leaves,op]
      change (bs,v) ∈ ((leaves C w t l s).map (consChoice false)).disjUnion
        ((leaves C w t h s).map (consChoice true)) _ ↔
        (bs,true) ∈ (TeamContraction.Replay.leaves C check t l s).map (consChoice false) ∪
          (TeamContraction.Replay.leaves C check t h s).map (consChoice true)
      simp only [Finset.mem_disjUnion,Finset.mem_union,mem_prefix,ih,check]
    | halt b => cases b <;> simp [leaves, TeamContraction.Replay.leaves,op,eq_comm]
    | _ => simp [leaves,TeamContraction.Replay.leaves,op,ih]

/-- A dictionary entry is exactly a native accepting replay at the stated clock, with
all of its choice bits consumed and the indicated scalar returned by its terminal state. -/
theorem mem_leaves_iff (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) (v : F) :
    (bs,v) ∈ leaves C w t q s ↔ ∃ k < t, ∃ u out,
      StackRuns (replay C) k (q,bs) s (u,[]) out ∧ C u = .halt true ∧ w u = v := by
  classical
  rw [mem_test_iff, TeamContraction.Replay.mem_leaves_iff]
  simp

/-- A complete consumed choice tape determines at most one field output, including zero. -/
theorem output_unique (C : StackCode K Q) (w : Q → F) (t : ℕ) (q : Q)
    (s : Stacks K) (bs : List Bool) {v v' : F}
    (hv : (bs,v) ∈ leaves C w t q s) (hv' : (bs,v') ∈ leaves C w t q s) : v = v' := by
  obtain ⟨_,_,u,_,run,halt,rfl⟩ := (mem_leaves_iff ..).mp hv
  obtain ⟨_,_,u',_,run',halt',rfl⟩ := (mem_leaves_iff ..).mp hv'
  have he := TeamContraction.Replay.terminal_unique run run'
    (show replay C (u,[]) = .halt true by simp [replay,halt])
    (show replay C (u',[]) = .halt true by simp [replay,halt'])
  exact congrArg w (congrArg Prod.fst he.2.1)

end FieldReplay

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamLink
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLink

open VPVNP.RAMTape TeamPrivateFragment

variable {K L Q R : Type} [DecidableEq K] [DecidableEq L]

/-- A fragment replay can be embedded in a larger nondeterministic machine with precisely
the same consumed choice prefix, including when its normal halt becomes a continuation. -/
theorem replay_lift {src : StackCode K Q} {t q bs s q' rest out}
    (run : StackRuns (replay src) t (q,bs) s (q',rest) out)
    (target : StackCode L R) (ports : K → L) (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (rows : ∀ q, (src q).returns = false → target (labels q) = (src q).rename ports labels) :
    StackRuns (replay target) t (labels q,bs) (installStacks ports base s) (labels q',rest) (installStacks ports base out) := by
  let rename (p : Q × List Bool) := (labels p.1, p.2)
  apply run.lift ports hp rename base
  rintro ⟨q, bs⟩ h
  have hc : (src q).returns = false := by
    cases hs : src q <;> first | rfl | simp [replay, hs] at h
  rw [show rename (q,bs) = (labels q,bs) from rfl, replay, rows q hc, replay]
  cases hs : src q <;> simp only [StackOp.rename, Function.comp_def, rename, id_eq]
  cases bs <;> simp; split <;> rfl

end TeamLink

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamBurstProbeGeometry
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP BurstRAM RAMSerialization
open TeamBurstProbeStep (next)
variable {w : ℕ}

/-- The logical four-field reads emitted by a burst with the indicated old-word choices. -/
def claimed (address tick : ℕ) : List (Word w) → List (TeamRecords.Record (Word w))
  | [] => []
  | v :: vs => ⟨address,tick,v,v⟩ :: claimed (address+1) (tick+1) vs

end TeamBurstProbe

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseFactorCode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)

/-- Relocate a cell bit port behind the guessed auxiliary prefix. -/
def Port.shift (p : Port) (off : ℕ) : Port := {p with base := off + p.base}

@[simp] theorem Port.atBit_shift (p : Port) (off i k : ℕ) :
    (p.shift off).atBit i k = off + p.atBit i k := by simp [Port.shift, Port.atBit, Nat.add_assoc]

/-- Only the outer usage-bit port is absolute inside a one-copy table; its own
table arguments are relative to the physical base of the box copy. -/
def Factor.shift (off : ℕ) : Factor → Factor
  | .unary i p => .unary i (p.shift off)
  | f => f

/-- A local observation updates success and sign, without evaluating the field
coefficient associated with its optional gadget identifier. -/
def updateObservation (obs : Option (Bool × Option ℕ)) (f : Flags) : Flags :=
  ⟨f.ok && obs.isSome, f.minus ^^ (obs.map Prod.fst).getD false⟩

/-- Check the factor and toggle the sign only for a selected negative entry. -/
def factorBody (aux : ℕ) : FactorBody := fun f _ off copy =>
  let g := f.shift aux
  let physical := NatExpr.add (.lit aux) off
  .seq (factorPass physical copy g).guard (factorSign physical g).sign

/-- Read a particular gadget-position indicator on a physical occurrence. Missing
entries have no selected position and are separately rejected by the validity scan. -/
def selected (id : ℕ) (bank : ℕ → Bool) (o : Occurrence) : Bool :=
  ((o.factor.observe bank o.offset o.copy).bind Prod.snd) == some id

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix CellMacro

/-- Bounds on the actual physical wires read by this one profile. All count flags
are in the stated rectangular slabs. Route terms can be out of range on malformed
metadata, so their syntactic flag reads are bounded explicitly as well. -/
structure ReadBound (base off copies : ℕ) (s : CellSparse.Port) (w terms : ℕ) (routes : List Route)
    (A : ℕ) : Prop where
  /-- Reads of all original selector bits. -/
  selector : ∀ i < copies, ∀ k < w, off+s.atBit i k ≤ A
  /-- Reads in the auxiliary slabs initialized by the profile. -/
  flags : ∀ t < terms, ∀ i ≤ copies, ∀ k ≤ copies, address (termBase base copies t) copies i k ≤ A
  /-- Actual reads in each fixed route body, including rejected records. -/
  lanes : ∀ r ∈ routes, ∀ i < copies, ∀ k ≤ copies, ∀ j < r.lanes,
    off+r.original.atBit i j ≤ A ∧ off+r.compact.atBit k j ≤ A ∧
      address (termBase base copies r.term) copies i k ≤ A

theorem wordIs_nodes («as» : List NatExpr) (j : ℕ) : (wordIs «as» j).nodes = 10*«as».length+1 := by
  induction «as» generalizing j with
  | nil => rfl
  | cons a «as» ih =>
    simp only [wordIs,Term.nodes,Term.nodes_equal,List.length_cons]
    rw [ih]; omega

theorem wordIs_bounded («as» : List NatExpr) (j : ℕ) (e : List ℕ) (A : ℕ)
    (h : ∀ a ∈ «as», a.eval e ≤ A) : (wordIs «as» j).Bounded e A := by
  induction «as» generalizing j with
  | nil => trivial
  | cons a «as» ih =>
    refine ⟨?_, ih _ (fun x hx => h _ (.tail _ hx))⟩
    rw [Term.bounded_equal]
    exact ⟨h _ List.mem_cons_self,trivial⟩

@[simp] theorem selectTerm_nodes (off : ℕ) (s : CellSparse.Port) (w t : ℕ) (i : NatExpr) :
    (selectTerm off s w t i).nodes = 10*w+1 := by simp [selectTerm,wordIs_nodes]

/-- A bound for the number of nodes in every expression guarded by a profile record. -/
def maxNodes (w terms : ℕ) := (40*w+40)*(terms+1)

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileWeaken
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Every bit address, including those compared to a zero bit, shifts uniformly
when a word test is nested under one fresh lexical counter. -/
theorem weaken_wordIs («as» : List NatExpr) (t : ℕ) :
    (wordIs «as» t).weaken = wordIs («as».map NatExpr.weaken) t := by
  induction «as» generalizing t with
  | nil => rfl
  | cons a «as» ih =>
    simp only [List.map_cons,wordIs,Term.equal,Term.weaken,ih]

/-- The prefix-candidate loop uses the same physical bit addresses with the
enclosing copy variable shifted outward by one. -/
theorem Profile.weaken_selectTerm (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) :
    (selectTerm off p w t i).weaken = selectTerm off p w t i.weaken := by
  unfold selectTerm
  rw [weaken_wordIs,List.map_map]
  rfl

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteTeamReplayValue
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTeam

open TeamContraction VPVNP.RAMTape VPVNP.UniversalMachine Filter
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {K Q : Type} [DecidableEq K] [Fintype K] [Fintype Q]
variable {R r t d link inner n : ℕ} {Edge : Type}

/-- Accepting executions at one literal site. Their keys are the exact consumed
choices and their values come from the actual terminal labels. -/
def physicalLeaves (G : Wiring R r t d link inner n Edge) (input : K) (C : StackCode K Q)
    (w : Q → F) (start : Q) (u : ℕ) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (team : Fin (R+1)) (j : Fin r) : Finset (List Bool × F) :=
  FieldReplay.leaves C w (n^u) start (StackCompiler.labeledInput input (G.input pin ext int team j))

end FieldTeam

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.FiniteProductReplay
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldStack

open VPVNP.RAMTape TeamPrivateFragment

variable {K Q : Type} [DecidableEq K] {F : Type*} [Field F] [Fintype F]

omit [DecidableEq K] in
theorem replay_row (c : StackCode K Q) (w : Q → F) (q : Q) (bs : List Bool) (acc : F) :
    replay (productCode c w) ((q,Fintype.equivFin F acc),bs) =
      (replay c (q,bs)).rename id (fun z => ((z.1,Fintype.equivFin F (acc*w q)),z.2)) := by
  cases op : c q with
  | choose l h => cases bs with
    | nil => simp [replay,productCode,op,StackOp.rename]
    | cons b bs => cases b <;> simp [replay,productCode,op,StackOp.rename]
  | _ => simp [replay,productCode,op,StackOp.rename,Function.comp_def]

theorem lift_step (c : StackCode K Q) (w : Q → F) {q s u out}
    (h : StackStep (replay c) q s u out) (acc : F) :
    StackStep (replay (productCode c w)) ((q.1,Fintype.equivFin F acc),q.2) s
      ((u.1,Fintype.equivFin F (acc*w q.1)),u.2) out := by
  cases h with
  | push h => exact .push (by rw [replay_row,h]; rfl)
  | @pop k f h =>
    exact .pop (k := k) (f := fun b => (((f b).1,Fintype.equivFin F (acc*w q.1)),(f b).2))
      (by rw [replay_row,h]; rfl)
  | goto h => exact .goto (by rw [replay_row,h]; rfl)

/-- Every replay on the original program has a field-augmented replay with exactly
the same steps, consumed choice suffix and stack contents. -/
theorem replay_lift (c : StackCode K Q) (w : Q → F) {q s u out t}
    (h : StackRuns (replay c) t q s u out) (acc : F) :
    ∃ v : F, StackRuns (replay (productCode c w)) t ((q.1,Fintype.equivFin F acc),q.2) s
      ((u.1,Fintype.equivFin F v),u.2) out := by
  induction h generalizing acc with
  | nil => exact ⟨acc,.nil ..⟩
  | cons step _ ih =>
    obtain ⟨v,tail⟩ := ih (acc * w _)
    exact ⟨v,.cons (lift_step c w step acc) tail⟩

/-- Forgetting the finite control's accumulator recovers the literal original replay. -/
theorem replay_project (c : StackCode K Q) (w : Q → F) {q s u out t bs rest v v'}
    (h : StackRuns (replay (productCode c w)) t ((q,v),bs) s ((u,v'),rest) out) :
    StackRuns (replay c) t (q,bs) s (u,rest) out := by
  have lift := TeamLink.replay_lift h c id Function.injective_id Prod.fst s (by
    rintro ⟨z,i⟩ _
    simp only [productCode]
    cases c z <;> rfl)
  have same (b : Stacks K) : installStacks id s b = b := funext fun i => installStacks_at Function.injective_id s b i
  simpa only [same] using lift

omit [DecidableEq K] in
theorem halt_iff (c : StackCode K Q) (w : Q → F) (q : Q) (v : Fin (Fintype.card F)) :
    productCode c w (q,v) = .halt true ↔ c q = .halt true := by
  cases op : c q <;> simp [productCode,op]

/-- The accepting field leaves and signed leaves have precisely the same physical
choice tapes at the same clock. -/
theorem accepting_choices_iff (c : StackCode K Q) (w term : Q → F) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) (bs : List Bool) (acc : F) :
    (∃ v, (bs,v) ∈ FieldReplay.leaves (productCode c w) (productOutput w term) t (q,Fintype.equivFin F acc) s) ↔
      ∃ sg, (bs,sg) ∈ TeamContraction.Replay.leaves c neg t q s := by
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨k,hk,⟨u,acc'⟩,out,run,halt,_⟩ := (FieldReplay.mem_leaves_iff ..).mp hv
    exact ⟨neg u,(TeamContraction.Replay.mem_leaves_iff ..).mpr ⟨k,hk,u,out,replay_project c w run,
      (halt_iff ..).mp halt,rfl⟩⟩
  · rintro ⟨sg,hm⟩
    obtain ⟨k,hk,u,out,run,halt,_⟩ := (TeamContraction.Replay.mem_leaves_iff ..).mp hm
    obtain ⟨v,hr⟩ := replay_lift c w run acc
    exact ⟨_,(FieldReplay.mem_leaves_iff ..).mpr ⟨k,hk,_,out,hr,(halt_iff ..).mpr halt,rfl⟩⟩

/-- Match each original signed accepting leaf with the unique instrumented leaf
having exactly the same physical choice tape. -/
noncomputable def leafEquiv (c : StackCode K Q) (w term : Q → F) (neg : Q → Bool)
    (t : ℕ) (q : Q) (s : Stacks K) (acc : F) :
    ↥(TeamContraction.Replay.leaves c neg t q s) ≃
    ↥(FieldReplay.leaves (productCode c w) (productOutput w term) t (q,Fintype.equivFin F acc) s) := by
  let forward (x : ↥(TeamContraction.Replay.leaves c neg t q s)) :=
    (accepting_choices_iff c w term neg t q s x.val.1 acc).mpr ⟨x.val.2,x.property⟩
  let backward (x : ↥(FieldReplay.leaves (productCode c w) (productOutput w term) t (q,Fintype.equivFin F acc) s)) :=
    (accepting_choices_iff c w term neg t q s x.val.1 acc).mp ⟨x.val.2,x.property⟩
  refine { toFun := fun x => ⟨(x.val.1,(forward x).choose),(forward x).choose_spec⟩
           invFun := fun x => ⟨(x.val.1,(backward x).choose),(backward x).choose_spec⟩
           left_inv := ?_
           right_inv := ?_ }
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    exact TeamContraction.Replay.sign_unique c neg t q s x.val.1 (backward ⟨(x.val.1,(forward x).choose),(forward x).choose_spec⟩).choose_spec x.property
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · rfl
    exact FieldReplay.output_unique _ _ _ _ _ x.val.1 (forward ⟨(x.val.1,(backward x).choose),(backward x).choose_spec⟩).choose_spec x.property

end FieldStack

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.VPVNP.RAMTapeSortReplayInput
section

namespace OAI
namespace Computability
namespace VPVNP

namespace RAMTape.SortReplay

open BurstRAM RAMMemory RAMSort RAMSerialization RAMBoundary Boundary

variable {w : ℕ}

/-- Initial five-word records at all row indices of a site, including empty slots. -/
def emittedBlock (hw : 2 ≤ w) (e : ℕ) (records : List (WordRecord w)) : Wires (2+e) (RawSlot w) :=
  fun i => (recordFormat hw).words (RecordBuffer.slots (2^e) records (recordPosition e i))

end RAMTape.SortReplay

end VPVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellReportedWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)

/-- Check every supplied digit against the corresponding bit of the candidate integer. -/
def digitChecks (off : ℕ) (bits : List ℕ) (k : NatExpr) : Term :=
  Term.all (bits.zipIdx.map fun bi =>
    (Term.wire (.lit (off+bi.1))).equal (.paramBit k (.lit bi.2)))

/-- If candidate `k` is marked, the reported binary count must equal `k`.
Counts beyond the range of the reported field are rejected. -/
def finishCount (base off cap : ℕ) (bits : List ℕ) : Stmt :=
  let k := NatExpr.index 0
  let flag := Prefix.flagTerm base cap (.lit cap) k
  .loop (.lit (cap+1)) (.ifEq (.sub k (.lit (min cap (2^bits.length-1)))) (.lit 0)
    (flag.implies (digitChecks off bits k)).guard flag.not.guard)

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellProfileAuxRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro (Op)
open scoped Classical

/-- A local scratch block around a private checker, encoded using two loops.
The loop bodies have constant description length. -/
def localFlags (len : ℕ) (checker : Stmt) : Stmt :=
  .seq (.loop (.lit len) (.fixed .guess))
    (.seq checker (.loop (.lit len)
      (.seq (.fixed (.literal false)) (.seq (.fixed .nand) (.fixed .guard)))))

/-- Compact scoped checker for a complete profile record. Auxiliary arrays
are never carried across a record boundary. -/
def profileRow (copies : ℕ) (selector : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) : Stmt :=
  let len := Profile.auxSize copies hist.length
  localFlags len (Profile.profileGen 0 len copies selector w hist routes)

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordGuards
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical

/-- One compact private guard for each kind of sparse public record. -/
def recordGuard (boxes : List (List Factor)) : Record → Stmt
  | .zero copies lanes p => zeroRow copies lanes p
  | .equal copies lanes p q => equalRow copies lanes p q
  | .profile copies s w hist routes => profileRow copies s w hist routes
  | .box id _ _ _ => (Term.lit (decide (id < boxes.length))).guard

/-- The full descriptor stream for public record validity. -/
def Directory.recordGuards (D : Directory) := sequence (D.records.map (recordGuard D.boxes))

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetSteps
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open Profile (data)
open scoped Classical

/-- Number of factor occurrences, computed by multiplying sparse multiplicities. -/
def Directory.visitCount (D : Directory) : ℕ :=
  (D.blocks.map fun b => b.copies * b.factors.length).sum

/-- A missing gadget entry has no identifier. A present one must lie in the
directory of announced counts. The ordinary factor scan also checks presence. -/
def rangeTerm (limit : ℕ) (off : NatExpr) : Factor → Term
  | .gadget ws rows => (rowTest (tableWires off ws) (fun id => decide (limit ≤ id)) rows).not
  | _ => .lit true

/-- Scan the sparse boxes to reject every observed identifier outside the report list. -/
def Directory.rangeGuard (D : Directory) : Stmt :=
  sweep (fun f _ off _ => (rangeTerm D.reportedCounts.length off f).guard) D.blocks 0

namespace Gadget

/-- One sparse body of the count traversal. The prefix index and physical bit
offset vary with the lexical copy counter. -/
def stepBody (cap aux id : ℕ) : FactorBody := fun f idx off _ =>
  Prefix.stepGen 0 cap idx (factorSelect (.add (.lit aux) off) id (f.shift aux))

end Gadget
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetAux
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Gadget

/-- The indicator of selecting this ID at an actual occurrence. -/
def matchAt (D : Directory) (id : ℕ) (bank : ℕ → Bool) (i : ℕ) : Bool :=
  (D.occurrences[i]?).any (selected id bank)

/-- Initialization, prefix transitions, and the reported multiplicity at the sole active final
flag. The data bank begins at `off` behind the allocated flags. -/
def Accept (cap off : ℕ) (bits : List ℕ) (id : ℕ) (D : Directory) (b : ℕ → Bool) : Prop :=
  Prefix.Valid cap cap (matchAt D id (Profile.data off b)) (fun i k => b (Prefix.address 0 cap i k)) ∧
    ∀ k ≤ cap, b (Prefix.address 0 cap cap k) = true → word (Profile.data off b) bits = k

/-- The unique exhaustive physical bit vector of gadget-prefix flags. -/
def canonicalAux (D : Directory) (id : ℕ) (bank : ℕ → Bool)
    (q : Fin ((D.occurrences.length+1)*(D.occurrences.length+1))) : Bool :=
  let cap := D.occurrences.length
  let z := (finProdFinEquiv (m := cap+1) (n := cap+1)).symm q
  decide (Prefix.count (matchAt D id bank) z.1.val = z.2.val)

end CellSparse.Gadget

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetRows
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open scoped Classical

namespace Gadget

/-- Check a whole one-hot prefix table followed by the announced binary count. -/
def checker (D : Directory) (id : ℕ) (bits : List ℕ) : Stmt :=
  let cap := D.visitCount
  let aux := (cap+1)*(cap+1)
  .seq (Prefix.initGen 0 cap) (.seq (sweep (stepBody cap aux id) D.blocks 0) (finishCount 0 aux cap bits))

/-- The guessed scratch rectangle is local to one subtotal check. -/
def row (D : Directory) (id : ℕ) (bits : List ℕ) : Stmt :=
  localFlags ((D.visitCount+1)*(D.visitCount+1)) (checker D id bits)

end Gadget

/-- Reuse the original wire assignment for every reported gadget position. -/
def Directory.subtotalGuards (D : Directory) : Stmt :=
  sequence (D.reportedCounts.zipIdx.map fun z => Gadget.row D z.2 z.1)

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBoxCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Bound both the arity of each key and the number of stored rows. -/
def Factor.TableBound (f : Factor) (M : ℕ) : Prop :=
  match f with
  | .truth ws rs | .sign ws rs => ws.length ≤ M ∧ rs.length ≤ M
  | .gadget ws rs => ws.length ≤ M ∧ rs.length ≤ M
  | .unary .. => True

/-- Bound the literal wire addresses consulted by a factor at a particular copy. -/
def Factor.ReadBound (f : Factor) (off copy A : ℕ) : Prop :=
  match f with
  | .truth ws _ | .sign ws _ | .gadget ws _ => ∀ w ∈ ws, off + w ≤ A
  | .unary w p => off + w ≤ A ∧ p.atBit copy 0 ≤ A

/-- Relocating the public use bit never changes table dimensions. -/
@[simp] theorem Factor.tableBound_shift (f : Factor) (aux M : ℕ) :
    (f.shift aux).TableBound M ↔ f.TableBound M := by cases f <;> rfl

/-- Uniform syntax-node bound for any pass, sign, range or gadget-ID test. -/
def factorNodeBound (M : ℕ) := (10*M+10)*(M+1)

theorem rowTest_member {α : Type} («as» : List NatExpr) (p : α → Bool) (rs : List α)
    (t : Term) (h : t ∈ rs.zipIdx.filterMap (fun z => if p z.1 then some (wordIs «as» z.2) else none)) :
    ∃ j, t = wordIs «as» j := by
  obtain ⟨z, _, hz⟩ := List.mem_filterMap.mp h
  split at hz
  · exact ⟨z.2, (Option.some.inj hz).symm⟩
  · contradiction

/-- Physical span and table dimensions for every occurrence, prior to adding a scratch bank. -/
def Directory.BoxBounds (D : Directory) (M A : ℕ) : Prop :=
  ∀ o ∈ D.occurrences, o.factor.TableBound M ∧ o.factor.ReadBound o.offset o.copy A

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseSignedResult
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

abbrev readObservation (bank : ℕ → Bool) (o : Occurrence) :=
  o.factor.observe bank o.offset o.copy

/-- Accumulate the presence and sign of all private factors, in directory order. -/
def Directory.factorFlags (D : Directory) (bank : ℕ → Bool) (f : Flags) : Flags :=
  D.occurrences.foldl (fun flags o => updateObservation (readObservation bank o) flags) f

/-- A missing gadget identifier contributes no count. A selected identifier must belong to the
reported vector, including when the finite-field entry at that position equals zero. -/
def selectedInRange (limit : ℕ) (bank : ℕ → Bool) (o : Occurrence) : Bool :=
  ((readObservation bank o).bind Prod.snd).all fun a => decide (a < limit)

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.QuantumFactoring.NativeAIGAddWrapper
section

namespace OAI

section

namespace ExactQuantumFactoring.NativeAIG
open BitStackProgram BitStackProgram.Procedure

namespace Emission
theorem unaryLengthFoldBound {α : Type} (ea : α → List Bool) (xs : List α) (n i : ℕ) :
    (unaryCode ((xs.take i).foldl (fun n _ => n+1) n)).length ≤
      Polynomial.eval ((listCode ea xs).length + (unaryCode n).length) Polynomial.X := by
  rw [fold_count]
  simp only [unaryCode, List.length_replicate, Polynomial.eval_X, List.length_take]
  have hh := list_length_le_code ea xs
  omega

noncomputable def listUnaryLength {α : Type} (ea : α→List Bool) (d : α) :
    Procedure (listCode ea) unaryCode List.length := by
  let step:=unarySuccessor.comp (second ea unaryCode)
  let rep:=foldList d step Polynomial.X (by
    intro xs n i
    change (unaryCode ((xs.take i).foldl (fun n _=>n+1) n)).length≤_
    rw [fold_count]
    simp only [unaryCode,List.length_replicate,Polynomial.eval_X,List.length_take]
    have hh:=list_length_le_code ea xs
    omega)
  let start:=(identity (listCode ea)).pair (Procedure.constant (listCode ea) unaryCode 0)
  exact (rep.comp start).congrFun (by
    intro xs;simpa only [Function.comp_apply,id_eq,Nat.zero_add] using fold_count xs 0)

end Emission
end ExactQuantumFactoring.NativeAIG

end

end OAI

end

-- OAI.Computability.BorderVNP.CellBoxFactorCompact
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- One-copy size of the stored comparison matrix, including its empty boundaries. -/
def Factor.staticMass : Factor → ℕ
  | .truth ws rs | .sign ws rs => (ws.length+1)*(rs.length+1)
  | .gadget ws rs => (ws.length+1)*(rs.length+1)
  | .unary .. => 1

@[simp] theorem Factor.staticMass_shift (f : Factor) (aux : ℕ) :
    (f.shift aux).staticMass = f.staticMass := by cases f <;> rfl

/-- Bound private metadata dimensions and the named wire, base and stride fields. -/
def Factor.FieldBound (f : Factor) (M : ℕ) : Prop :=
  f.TableBound M ∧ match f with
    | .truth ws _ | .sign ws _ | .gadget ws _ => ∀ w ∈ ws, w ≤ M
    | .unary w p => w ≤ M ∧ p.base ≤ M ∧ p.copyStride ≤ M ∧ p.laneStride ≤ M

def capacity (M : ℕ) := 100*(M+2)^2

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TeamTapeSortingFields
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMLayout RAMMemory RAMSerialization RAMSort RAMTape RAMBoundary

/-- Raw shared link assignments. A raw slot is five fixed-width words, equivalently
`5*w` independently supplied bits via `RAMSerialization.arrayBits`. -/
abbrev Fields (d e w : ℕ) :=
  (Fin (2^d - 1) → RawSlot w) × (Layer d → Word d → Fin (blockBits (2^e) w) → Bool)

variable {d e w : ℕ}

/-- Fixed-width input array read by the existing named-stack post-pass. -/
def embedFields (a : Fields d e w) : SendArrays d (2^e) w :=
  (fun i => arrayBits 8 w (Fin.append (fun _ : Fin 3 => 0) (a.1 i)), a.2)

/-- Predecessor payload, clamped to zero before the first block. -/
def incoming (a : Fields d e w) (v : Word d) : RawSlot w :=
  if h : 0 < v.val then a.1 ⟨v.val-1, by have := v.isLt; omega⟩ else fun _ => 0

/-- Outgoing last-slot payload, clamped to zero after the last block. -/
def outgoing (a : Fields d e w) (v : Word d) : RawSlot w :=
  if h : v.val+1 < 2^d then a.1 ⟨v.val, by omega⟩ else fun _ => 0

/-- Parsed memory links at the physical sorting and boundary positions. -/
def memory (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w) :=
  (unpackMessages (parseMessages hw hc (embedFields a))).memory

theorem parseBoundary (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w)
    (i : Fin (2^d-1)) :
    (memory hw hc a).lastRecords i = (parsedSlot hw (a.1 i)).record := by
  change ((successorFormat hw hc).parse ((arrayBits 8 w).symm ((embedFields a).1 i))).lastRecord.map _ = _
  simp [embedFields, successorFormat, parsedSlot]

/-- A raw assignment passes all format checks at this site. The two endpoint checks
include empty records with nonzero payload or unrecognized tags. -/
def FormatAt (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w) (a : Fields d e w) (v : Word d) : Prop :=
  SortReplay.Canonical hw (incoming a v) ∧ SortReplay.Canonical hw (outgoing a v) ∧
    SortCanonical hw hc (embedFields a) v

/-- Encode all typed messages, using the exact format of a boundary record and of a
sorting block, with every empty slot canonically zero. -/
def encodeFields (hw : 2 ≤ w) (m : MemoryMessages (2+e) d w) (hf : m.FitsWord) : Fields d e w :=
  (fun i => (recordFormat hw).words (narrowSlot (m.lastRecords i) (hf.2 i)),
   fun l v => (blockFormat (2^e) hw).encode (fun i =>
     narrowSlot (m.sortSends l v ((recordPosition e).symm i)).record (hf.1 l v _)))

/-- Packing and parsing recover both families of messages exactly. -/
theorem memory_encode (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (m : MemoryMessages (2+e) d w) (hf : m.FitsWord) :
    memory hw hc (encodeFields hw m hf) = m := by
  apply MemoryMessages.ext
  · funext l v i
    apply congrArg OrderedSlot.mk
    change (((blockFormat (2^e) hw).parse ((arrayBits _ w).symm
      ((encodeFields hw m hf).2 l v))) (recordPosition e i)).map _ = _
    simp only [encodeFields, Format.encode, Equiv.symm_apply_apply, Format.parse_words,
      Equiv.symm_apply_apply, widen_narrowSlot]
  · funext i
    rw [parseBoundary]
    simp only [parsedSlot, encodeFields, Format.parse_words, widen_narrowSlot]

/-- Every true typed exchange has a well-formed encoding at every owner and peer. -/
theorem format_encode (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (m : MemoryMessages (2+e) d w) (hf : m.FitsWord) (v : Word d) :
    FormatAt hw hc (encodeFields hw m hf) v := by
  constructor
  · by_cases hv : 0 < v.val
    · simp [SortReplay.Canonical, incoming, hv, encodeFields, Format.parse_words]
    · simp only [incoming, dite_eq_right hv]; rfl
  constructor
  · by_cases hv : v.val+1 < 2^d
    · simp [SortReplay.Canonical, outgoing, hv, encodeFields, Format.parse_words]
    · simp only [outgoing, dite_eq_right hv]; rfl
  · intro l
    simp only [messageBits, parseMessages, embedFields, encodeFields, Format.encode,
      Equiv.symm_apply_apply, Format.parse_words]
    exact ⟨rfl, rfl⟩

/-- Sender canonicality and equality of the parsed data determine every individual link
bit. In particular a malformed last-slot message cannot create a second transcript. -/
theorem fields_eq_encode (hw : 2 ≤ w) (hc : 2^d * 2^e < 2^w)
    (a : Fields d e w) (m : MemoryMessages (2+e) d w) (hf : m.FitsWord)
    (ha : ∀ v, FormatAt hw hc a v) (hm : memory hw hc a = m) : a = encodeFields hw m hf := by
  subst m
  apply Prod.ext
  · funext i
    have hi := i.isLt
    let v : Word d := ⟨i.val, by omega⟩
    have ho : outgoing a v = a.1 i := by simp [outgoing, v, show i.val+1 < 2^d by omega]
    have hcan := (ha v).2.1
    rw [ho] at hcan
    have hword := parseBoundary hw hc a i
    let parsed := (recordFormat hw).parse (a.1 i)
    have hparsed : narrowSlot ((memory hw hc a).lastRecords i) (hf.2 i) = parsed := by
      have he := widen_narrowSlot ((memory hw hc a).lastRecords i) (hf.2 i)
      exact (Option.map_injective WordRecord.record_injective) (he.trans hword)
    change a.1 i = (recordFormat hw).words _
    exact hcan.symm.trans (congrArg (recordFormat hw).words hparsed.symm)
  · funext l v
    have hcan := ((ha v).2.2 l).1
    change a.2 l v = (blockFormat (2^e) hw).encode _ at hcan ⊢
    rw [hcan]
    apply congrArg (blockFormat (2^e) hw).encode
    funext i
    apply Option.map_injective WordRecord.record_injective
    rw [widen_narrowSlot]
    simp [memory, unpackMessages]

end TeamTapeSorting

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSparseCompiled
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro
open scoped Classical

/-- Both conditions on the list of advertised gadget counts. -/
def Directory.countGuards (D : Directory) : Stmt := .seq D.rangeGuard D.subtotalGuards

/-- Check an assignment to the cell's private and external wires. -/
def Directory.checkAssignment (D : Directory) : Stmt :=
  .seq D.recordGuards (.seq (sweep (factorBody 0) D.blocks 0) D.countGuards)

/-- The sole private-wire guessing block followed by the complete sparse validator. -/
def Directory.program (D : Directory) (privateWires : ℕ) : Stmt :=
  .seq (.loop (.lit privateWires) (.fixed .guess)) D.checkAssignment

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGadgetBudget
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

namespace Gadget

/-- A node cap covering both the occurrence transition test and final reported digits. -/
def nodeCap (M B : ℕ) := 4*factorNodeBound M+19 + (10*B+4)

/-- Cost per ID, including both loops that allocate and discard the scratch flags. -/
def rowWork (cap M A B : ℕ) :=
  let s := (cap+1)*(cap+1)
  (cap+2)*((cap+1)*guardCost (s+A) (nodeCap M B))+13*s

end Gadget

end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinsInput
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP BurstRAM

/-- The three fields extracted from each processor tape by the public input parser. -/
structure ProcessorFields (L : Layout) where
  /-- The whole literal, including its pinned program prefix and length words. -/
  literal : Fin L.processors → List Bool
  /-- The separate exterior bit strings in physical order. -/
  exterior : Fin L.processors → List (List Bool)
  /-- The final, literal-width array carrying the additional pins. -/
  pins : Fin L.processors → List Bool
  /-- Each literal has the publicly specified bit count. -/
  literal_length (i) : (literal i).length = L.literal
  /-- Each processor has an exterior block for every other team. -/
  exterior_count (i) : (exterior i).length = L.teams-1
  /-- Each partner block occupies the public link width. -/
  link_length (i) (bs : List Bool) (h : bs ∈ exterior i) : bs.length = L.link
  /-- The additional pin array has exactly the same width as the literal. -/
  pins_length (i) : (pins i).length = L.literal

namespace ProcessorFields

variable {L : Layout} (r : ProcessorFields L)

/-- One complete RAM initialization segment as returned by the processor's input parser. -/
def row (i : Fin L.processors) : List Bool :=
  TeamTapeInput.inputData (r.literal i) (r.exterior i) (r.pins i)

end ProcessorFields

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACallPrivate
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM TeamPrivateTape TeamPrivateFragment

namespace PrivateCell

/-- One symbol tape per stack of the cell bytecode interpreter. -/
abbrev tapeCount := Fintype.card CellMacro.Port

/-- One bit plane for each of blank, zero and one in the one-hot encoding. -/
abbrev symbolWidth := Fintype.card (Option Bool)

/-- The physical tape numbers of the three stack ports. -/
noncomputable def ports := Fintype.equivFin CellMacro.Port

/-- Blank is distinct from both input digits. -/
noncomputable def alphabet : Alphabet (Option Bool) symbolWidth := Alphabet.ofFintype none

/-- The fixed native table decoding the signed bytecode. -/
noncomputable def table := CellMacro.StackTape.table ports CellMacro.code CellMacro.negative

/-- The interpreter starts at fetch with all guards passing and positive sign. -/
def start : CellMacro.StackTape.Control CellMacro.State tapeCount :=
  .ready (⟨true, false⟩, .fetch)

/-- The native clock pays twice the stack budget bound on the serialized word interval. -/
def fuel (w len : ℕ) := 2 * (5 * (len * w) + 2)

/-- The bit planes installed at native entry for a given RAM burst. -/
noncomputable def initial {w : ℕ} (words : List (Word w)) :=
  tracks alphabet (input alphabet.blank some (ports .stream) (TeamPrivateCall.inputBits words))

end PrivateCell

variable {w : ℕ}

/-- A path starts on the increasing-address burst of its own directory row. -/
structure Frame.PrivatePath (f : Frame) (m : Memory w) (i : ℕ) where
  /-- Native transitions before the final halt check. -/
  time : ℕ
  /-- Time must leave one clock tick for that check. -/
  within : time < PrivateCell.fuel w (m (f.address i + 2)).val
  /-- Exact choices of this path, including guesses with equal successor states. -/
  choices : List Bool
  /-- Rejection or a signed accepting halt. -/
  sign : Option Bool
  /-- The binary tracks at the halt. -/
  finalTapes : Fin (PrivateCell.tapeCount * PrivateCell.symbolWidth) → Track
  /-- Execution of the fixed cell table on this row's live argument words. -/
  run : TeamPrivateFragment.Run (trackTable PrivateCell.alphabet PrivateCell.table) time
    PrivateCell.start (PrivateCell.initial (TeamRAM.previous m (f.burst m i))) choices sign finalTapes

/-- A native choice string fixes the running time, return sign and final tape state. -/
theorem unique_run {Q : Type*} {d : ℕ} {P : Table Q d} {t n q bs o u}
    (a : Run P n q t bs o u) {n' o' u'} (b : Run P n' q t bs o' u') :
    n = n' ∧ o = o' ∧ u = u' := by
  induction a generalizing n' o' u' with
  | stop h =>
    cases b <;> rename_i h' <;> simp_all
  | one h _ ih =>
    cases b with
    | stop h' => simp_all
    | one h' b =>
      rw [h] at h'
      cases h'
      exact (ih b).imp_left (congrArg Nat.succ)
    | two _ h' _ => simp_all
  | two bit h _ ih =>
    cases b with
    | one h' _ => simp_all
    | two _ h' b =>
      rw [h] at h'
      cases h'
      exact (ih b).imp_left (congrArg Nat.succ)

/-- Fixing the private choice string fixes the native time, signed halt and final tapes. -/
theorem Frame.PrivatePath.eq_of_choices {w : ℕ} {f : Frame} {m : Memory w} {i : ℕ}
    (a b : f.PrivatePath m i) (h : a.choices = b.choices) : a = b := by
  obtain ⟨n, hn, bs, o, u, ha⟩ := a
  obtain ⟨n', hn', bs', o', u', hb⟩ := b
  change bs = bs' at h
  subst bs'
  obtain ⟨rfl, rfl, rfl⟩ := unique_run ha hb
  rfl

/-- The exact private event payload recorded by the outer RAM. -/
def Frame.PrivatePath.outcome {f : Frame} {m : Memory w} {i : ℕ} (p : f.PrivatePath m i) : Outcome :=
  (p.choices, TeamPrivateCall.sign p.sign)

/-- Consecutive rows carry their own path types. Only the owning team can
construct a call, and a skipped row carries no private choices. -/
inductive Frame.PrivatePaths (f : Frame) (m : Memory w) : ℕ → List (Option Outcome) → Type
  | nil (i : ℕ) : f.PrivatePaths m i []
  | skip {i xs} (other : (m (f.address i)).val ≠ f.team) (tail : f.PrivatePaths m (i+1) xs) :
      f.PrivatePaths m i (none :: xs)
  | call {i xs} (owner : (m (f.address i)).val = f.team)
      (fits : (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w)
      (path : f.PrivatePath m i) (tail : f.PrivatePaths m (i+1) xs) :
      f.PrivatePaths m i (some path.outcome :: xs)

theorem privatePaths_heq {w : ℕ} {f : Frame} {m : Memory w} {i : ℕ} {xs ys}
    (p : f.PrivatePaths m i xs) (q : f.PrivatePaths m i ys) (h : xs = ys) : HEq p q := by
  induction p generalizing ys with
  | nil =>
    cases q with
    | nil => rfl
    | skip | call => cases h
  | skip other tail ih =>
    cases q with
    | nil | call => cases h
    | skip _ tail' =>
      obtain ⟨_, he⟩ := List.cons.inj h
      cases he
      cases eq_of_heq (ih tail' rfl)
      rfl
  | call owner fits p tail ih =>
    cases q with
    | nil | skip => cases h
    | call _ _ p' tail' =>
      obtain ⟨he, htail⟩ := List.cons.inj h
      have hp := p.eq_of_choices p' (congrArg Prod.fst (Option.some.inj he))
      subst p'
      cases htail
      cases eq_of_heq (ih tail' rfl)
      rfl

/-- An outcome list fixes every private path, so typed replay introduces no multiplicity. -/
instance {w : ℕ} {f : Frame} {m : Memory w} {i : ℕ} {xs} : Subsingleton (f.PrivatePaths m i xs) :=
  ⟨fun p q => eq_of_heq (privatePaths_heq p q rfl)⟩

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionPinSlots
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA.Pins

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Dimensions and scratch bases for the pin reader on one team of the signed contraction. -/
def Wiring.pinLayout (u : Fin (R+1)) (ibase hbase starbase : ℕ) : Layout :=
  ⟨u.val, R+1, r, G.program.length+t, link, d, ibase, hbase, starbase⟩

/-- Concrete data read by the processor-tape parser when its symbolic inputs are the
actual contraction slots. The routing stack follows these initialized RAM fields. -/
def Wiring.processorFields (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    ProcessorFields (G.pinLayout u ibase hbase starbase) where
  literal j := G.program ++ List.ofFn (G.literal u j)
  exterior j := exteriorRows u j (assignments ext (fun _ (_ : Edge) => false))
  pins j := List.ofFn (fun a : Fin (G.program.length+t) => OAI.Computability.BorderVNP.TeamContraction.pinBit pin u j a)
  literal_length _ := by simp [Wiring.pinLayout]
  exterior_count _ := exteriorRows_count ..
  link_length i := exteriorRows_width u i _
  pins_length _ := List.length_ofFn

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInputParser
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine Diagonal.Layout RoutingISA.Pins

variable {R r t d link inner n a : ℕ} {Edge : Type}

/-- Two self-delimiting compact binary public counts, for RAM input and interior routing. -/
def cutWidth (n : ℕ) : ℕ := 4 * Nat.clog 2 (n+1) + 2

/-- The fixed part of the literal tail contains the two real cut lengths. The rest of
the literal is free to hold site descriptions and other processor-specific advice. -/
def cutTail (n size inner : ℕ) (free : Fin a → Bool) : Fin (cutWidth n+a) → Bool :=
  let bits := TeamTapeInput.parameters (TeamTapeInput.digits n size) (TeamTapeInput.digits n inner)
    ++ List.ofFn free
  fun j => bits[j.val]'(by
    simpa [bits, cutWidth, TeamTapeInput.length_parameters] using j.isLt)

/-- A signed-contraction layout with the real public program and compact input
lengths installed in every processor literal. -/
def tapeWiring (p : UniversalMachine.Program) (free : Fin (R+1) → Fin r → Fin a → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link n : ℕ)
    (fit : 2*((programPrefix p).length+(cutWidth n+a))+R*link+inner ≤ n) :
    Wiring R r (cutWidth n+a) d link inner n Edge where
  program := programPrefix p
  literal u j := cutTail n (2*((programPrefix p).length+(cutWidth n+a))+R*link) inner (free u j)
  interior := interior
  fits := fit

end TeamContraction

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellFragmentControl
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape

variable {K T : Type} [DecidableEq K] [DecidableEq T] [Fintype T]

/-- Hide a set of named work registers at a fragment boundary. -/
def hide (r : Fragment (K ⊕ T)) : Fragment K where
  Scratch := T ⊕ r.Scratch
  body := r.body.onPorts (Equiv.sumAssoc ..)

/-- Pop a row tag and dispatch to the selected fragment. Missing tags reject. -/
def select (k : K) (lo hi : Fragment K) : Fragment K where
  Scratch := lo.Scratch ⊕ hi.Scratch
  body := .ofRoutine (Routine.popCase (.inl k) (Routine.halt false)
    (lo.body.onPorts (Sum.map id Sum.inl)).body (hi.body.onPorts (Sum.map id Sum.inr)).body)

/-- Consume a one marker before each body invocation, ending on an empty stream. -/
def each (k : K) (r : Fragment K) : Fragment K where
  Scratch := r.Scratch
  body := .ofRoutine (Routine.popLoop (.inl k) (fun _ => true) (.halt false) r.body.body)

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellFragmentWords
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

/-- Copy a stack verbatim, overwriting the destination. -/
def copyWord (src dst : K) : Fragment K where
  Scratch := Unit
  body := Structured.lower (copy (.inl src) (.inl dst) (.inr ()))

/-- Add a framed copy of the source to the front of the destination, consuming the source. -/
def prepend (src dst : K) : Fragment K where
  Scratch := Unit
  body := Structured.lower (prependRecord (.inl src) (.inl dst) (.inr ()))

def splitPorts (src dst : K) : Fin 3 → K ⊕ Unit := threeRegs (.inl src) (.inl dst) (.inr ())

/-- Remove one self-delimiting word from the source, putting its digits in order on the
empty destination and retaining the unconsumed suffix on the source. -/
def split (src dst : K) : Fragment K where
  Scratch := Unit
  body := (Structured.lower (splitPair (K := Fin 3) 1 0 2)).onPorts (splitPorts src dst)

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactDecode
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.RAMTape CellMacro.Generator

/-- Tagged data bits with a mandatory zero terminator. -/
abbrev frameBits := CellMacro.FieldDecoder.frame

/-- A fixed set of parser and output labels. -/
inductive Phase where
  | tag | digit | save (b : Bool) | padding | restore | emit (b : Bool) | reject
  deriving DecidableEq, Fintype

variable {K : Type} [DecidableEq K]

def routine (src dst : K) : Routine (K ⊕ Unit) Phase where
  entry := .tag
  code
    | .tag => .pop (.inl src) fun
      | none => some .reject
      | some true => some .digit
      | some false => some .padding
    | .digit => .pop (.inl src) fun b => some (b.elim .reject Phase.save)
    | .save b => .push (.inr ()) b (some .tag)
    | .padding => .pop (.inl src) fun
      | none => some .restore
      | some false => some .padding
      | some true => some .reject
    | .restore => .pop (.inr ()) fun b => b.map Phase.emit
    | .emit b => .push (.inl dst) b (some .restore)
    | .reject => .halt false

/-- A returning fixed-control decoder with one private bit stack. -/
def decode (src dst : K) : Fragment K where
  Scratch := Unit
  body := .ofRoutine (routine src dst)

def bank (s : Stacks K) (src dst : K) (input output back : List Bool) : Stacks (K ⊕ Unit) :=
  Sum.elim (Function.update (Function.update s src input) dst output) (fun _ => back)

section

variable (s : Stacks K) {src dst : K} (hd : src ≠ dst)

local notation "M" => Routine.standalone (routine src dst)
local notation "B" => bank s src dst

end

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactFrame
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactFrame

open VPVNP.BurstRAM ExactQuantumFactoring

/-- Number of physical words occupied by the terminated, padded input descriptor. -/
def wordCount (w : ℕ) (payload : List Bool) := (2*payload.length+1+w-1)/w

/-- Unused bits in the final word of the packed descriptor. -/
def padding (w : ℕ) (payload : List Bool) := wordCount w payload * w - (2*payload.length+1)

def firstWord (w : ℕ) (bs : List Bool) : Word w :=
  (bitsValue (fun j : Fin w => bs[j.val]?.getD false)).toFin

def blocks (w : ℕ) : ℕ → List Bool → List (Word w)
  | 0, _ => []
  | n+1, bs => firstWord w bs :: blocks w n (bs.drop w)

/-- Store the framed payload in consecutive words with the least significant bit first. -/
def pack (w : ℕ) (payload : List Bool) : List (Word w) :=
  blocks w (wordCount w payload) (frameBits payload ++ List.replicate (padding w payload) false)

end RoutingISA.CompactFrame

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactMachine
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.RAMTape

/-- Move the generator's reverse-order output onto the emptied row stack. -/
def reverseStream : Fragment IO :=
  Fragment.plain (VPVNP.EvaluatorRadixDivision.reverseOnto IO.out IO.row)

/-- All three deterministic stages share the same row, environment and output stacks. -/
def prepare (decode generate : Fragment IO) : Fragment IO := decode.seq (generate.seq reverseStream)

/-- Ports of the evaluator after the private generator has returned. -/
def bytePort (prep : Fragment IO) : CellMacro.Port → IO ⊕ prep.Scratch
  | .stream => .inl .row
  | .values => .inl .env
  | .scratch => .inl .out

/-- Finite controls of the deterministic preparation and the signed evaluator. -/
abbrev Label (prep : Fragment IO) := prep.body.State ⊕ CellMacro.State

/-- Initial Boolean flags and fetch instruction of the signed cell interpreter. -/
def byteStart : CellMacro.State := (⟨true,false⟩,.fetch)

/-- Returning from preparation enters bytecode fetch in the same instruction step. -/
def program (prep : Fragment IO) : StackCode (IO ⊕ prep.Scratch) (Label prep)
  | .inl q => (prep.body.body.code q).rename id (fun r => r.elim (.inr byteStart) Sum.inl)
  | .inr q => (CellMacro.code q).rename (bytePort prep) Sum.inr

/-- Sign at terminal instructions of the actual combined finite table. -/
def negative (prep : Fragment IO) : Label prep → Bool :=
  Sum.elim (fun _ => false) CellMacro.negative

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBitFeasible
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage Function

def tailProcedure : Procedure BitWord.val BitWord.val (fun w => ⟨w.val.tail⟩) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .drop ()
  bound := TimeBound.variable
  correct w := by
    refine ⟨1, by simp, ?_⟩
    simpa [single] using Eval.drop () (single () w.val)
  size w := by simp; omega

def headProcedure : Procedure BitWord.val boolCode (fun w => w.val.headD false) where
  Registers := Unit
  finite := inferInstance
  decEq := inferInstance
  input := ()
  output := ()
  program := .branch () (.push () false) (.seq (clear ()) (.push () false))
    (.seq (clear ()) (.push () true))
  bound := 2*TimeBound.variable + 4
  correct w := by
    rcases w with ⟨_ | ⟨b,l⟩⟩
    · refine ⟨2, by simp, ?_⟩
      have h : Eval (.push () false) (single () []) (single () [false]) 1 := by
        simpa [single] using Eval.push () false (single () [])
      exact Eval.branchNone (by simp) h
    · have h := Eval.seq (eval_clear_single () (b::l)) (Eval.push () b (fun _ : Unit => []))
      have e : Eval (.seq (clear ()) (.push () b)) (single () (b::l)) (single () [b])
          (2*(b::l).length + 3) := by convert h using 1 <;> simp [single]; omega
      refine ⟨1 + (2*(b::l).length + 3), by simp; omega, ?_⟩
      cases b
      · exact Eval.branchFalse (ls := l) (by simp) e
      · exact Eval.branchTrue (ls := l) (by simp) e
  size w := by simp

abbrev BitState := BitWord × ℕ

def step (s : BitState) : BitState :=
  if s.2 = 0 then s else (⟨s.1.val.tail⟩,s.2-1)

open Address

theorem step_poly : Poly step := by
  have hp : Poly (fun s : BitState => s.2-1) := OAI.Computability.BorderVNP.CellMacro.Address.nat_sub.comp (show Poly (fun s : BitState => (s.2,1)) by fun_prop)
  have ht : Poly (fun s : BitState => BitWord.mk s.1.val.tail) :=
    (show Poly (fun w : BitWord => BitWord.mk w.val.tail) from ⟨tailProcedure⟩).comp Poly.fst
  exact (Poly.cond (Poly.natZero.comp Poly.snd) Poly.id (ht.pair hp)).of_eq (by simp [step])

theorem step_size (s : BitState) : (Coding.code (step s)).length ≤ (Coding.code s).length := by
  by_cases h : s.2 = 0
  · simp [step, h]
  · change (pairCode BitWord.val Nat.bits (step s)).length ≤ (pairCode BitWord.val Nat.bits s).length
    simp only [step, h, ↓reduceIte]
    simp only [pairCode_length, Nat.size_eq_bits_len, List.length_tail]
    have := Nat.size_le_size (Nat.sub_le s.2 1)
    omega

theorem iterate_size (s : BitState) (k : ℕ) :
    (Coding.code (step^[k] s)).length ≤ (Coding.code s).length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [iterate_succ_apply']; exact (step_size _).trans ih

theorem scan_correct (l : List Bool) (i : ℕ) :
    ((step^[l.length] (⟨l⟩,i)).1.val.headD false) = l.getD i false := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih =>
    cases i with
    | zero =>
      have fixed : step (⟨b::l⟩,0) = (⟨b::l⟩,0) := rfl
      rw [iterate_fixed fixed]; rfl
    | succ i =>
      rw [List.length_cons, iterate_succ_apply]
      exact ih i

/-- A concrete binary stack procedure for arbitrary bit positions. Its clock is polynomial
in the binary input length even when the requested bit is beyond the word. -/
theorem testBit_poly : Poly (fun a : ℕ × ℕ => a.1.testBit a.2) := by
  have hi := step_poly.iterate TimeBound.variable (by
    intro n s i _
    have h := iterate_size s i
    simp only [TimeBound.eval_variable, pairCode_length]
    omega)
  have hw : Poly (fun n : ℕ => BitWord.mk n.bits) :=
    (Feasible.id Nat.bits).recode _ _ _ id (by intro n; rfl) (by intro n; rfl)
  have hs : Poly (fun a : ℕ × ℕ => (Unary.mk a.1.bits.length, (BitWord.mk a.1.bits,a.2))) :=
    (Poly.natBitLength.comp Poly.fst).pair ((hw.comp Poly.fst).pair Poly.snd)
  have hh : Poly (fun w : BitWord => w.val.headD false) := ⟨headProcedure⟩
  apply (hh.comp (Poly.fst.comp (hi.comp hs))).of_eq
  intro a
  rw [scan_correct, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]
  rfl

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellGeneratorDepth
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro.Address (depth)

/-- Actual limits for the finite generator dispatcher. Sequences do not consume
control depth. A comparison costs two extra arithmetic levels for its compiled
difference `(a-b)+(b-a)`. -/
def Stmt.FitsDepth (d h : ℕ) : Stmt → Prop
  | .nil | .fixed _ => True
  | .read a => depth a ≤ d
  | .bit a b => depth a ≤ d ∧ depth b ≤ d
  | .seq a b => a.FitsDepth d h ∧ b.FitsDepth d h
  | .loop a s => 0 < h ∧ depth a ≤ d ∧ s.FitsDepth d (h-1)
  | .ifEq a b s t => 0 < h ∧ max (depth a) (depth b) + 2 ≤ d ∧ s.FitsDepth d (h-1) ∧ t.FitsDepth d (h-1)

/-- Boolean tests include an addition of the temporary-stack depth at each read. -/
def Term.FitsAddr (d : ℕ) : Term → Prop
  | .lit _ => True
  | .wire a => depth a + 1 ≤ d
  | .paramBit a b => depth a ≤ d ∧ depth b ≤ d
  | .not a => a.FitsAddr d
  | .and a b | .or a b => a.FitsAddr d ∧ b.FitsAddr d

@[simp] theorem depth_weaken (a : NatExpr) : depth a.weaken = depth a := by
  induction a <;> simp [NatExpr.weaken,depth, *]

@[simp] theorem Term.weaken_fitsAddr (a : Term) (d : ℕ) : a.weaken.FitsAddr d ↔ a.FitsAddr d := by
  induction a <;> simp [weaken,FitsAddr, *]

@[simp] theorem Term.equal_fitsAddr (a b : Term) (d : ℕ) :
    (a.equal b).FitsAddr d ↔ a.FitsAddr d ∧ b.FitsAddr d := by simp [equal,FitsAddr]

namespace Prefix

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellRecordScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

/-- Record stream with an iteration marker in front of each self-delimiting command. -/
def records : List (List Bool) → List Bool
  | [] => []
  | row :: rest => true :: (codeWord row ++ records rest)

def rowPorts : IO → IO ⊕ Unit
  | .row => .inr ()
  | .env => .inl .env
  | .out => .inl .out

def iteration (handler : Fragment IO) : Fragment (IO ⊕ Unit) :=
  (Fragment.split (.inl .row) (.inr ())).seq (handler.mount rowPorts)

/-- A finite driver for every sparse command list handled by the given fixed dispatcher. -/
def scan (handler : Fragment IO) : Fragment IO :=
  (Fragment.each (.inl .row) (iteration handler)).hide

def work (rest env out row : List Bool) : Stacks (IO ⊕ Unit) :=
  Sum.elim (io rest env out) fun _ => row

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellDirectoryWire
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

/-- Length followed by the concatenation of the elements' word sequences. -/
def fieldList {α : Type} (enc : α → List ℕ) (xs : List α) : List ℕ :=
  xs.length :: xs.flatMap enc

/-- Three word fields for a possibly strided assignment-bank port. -/
def port (p : Port) : List ℕ := [p.base,p.copyStride,p.laneStride]

/-- One profile route uses two scalar fields and two ports. -/
def route (r : Route) : List ℕ := [r.term,r.lanes] ++ port r.original ++ port r.compact

/-- One length-prefixed vector of scalar words. -/
def vector (xs : List ℕ) : List ℕ := xs.length :: xs

/-- Tagged representation of one private factor, including its one-copy table. -/
def factor : Factor → List ℕ
  | .truth ws rs => [0] ++ vector ws ++ vector (rs.map Bool.toNat)
  | .sign ws rs => [1] ++ vector ws ++ vector (rs.map Bool.toNat)
  | .gadget ws rs => [2] ++ vector ws ++ vector rs
  | .unary i p => [3,i] ++ port p

/-- Tagged representation of a public sparse record. -/
def record : Record → List ℕ
  | .zero c l p => [0,c,l] ++ port p
  | .equal c l p q => [1,c,l] ++ port p ++ port q
  | .box id base c stride => [2,id,base,c,stride]
  | .profile c p w hist rs => [3,c] ++ port p ++ [w] ++ vector hist ++ fieldList route rs

/-- Complete compact word input to the private evaluator. -/
def words (D : Directory) (privateWires : ℕ) : List ℕ :=
  [privateWires] ++ fieldList (fieldList factor) D.boxes ++ fieldList record D.records ++
    fieldList vector D.reportedCounts

/-- Actual bit framing consumed by the private stack machine. -/
def bits (D : Directory) (privateWires : ℕ) : List Bool :=
  CellMacro.Generator.records ((words D privateWires).map Nat.bits)

/-- The single packed burst delimits the typed packet and leaves external
assignment bits in their physical stack order. -/
def input (D : Directory) (privateWires : ℕ) (external : List Bool) : List Bool :=
  RationalHitting.StackLanguage.codeWord (bits D privateWires) ++ external

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLoopCounter
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

/-- Release a port's contents before returning to the caller. -/
def erase (k : K) : Fragment K := plain (Structured.lower (clear k))

/-- Increment and normalize the canonical little-endian counter held on a caller port. -/
def advance (k : K) : Fragment K where
  Scratch := Bool
  body := Structured.lower <| .seq (increment (.inl k) (.inr false) (.inr true))
    (normalize (.inl k) (.inr false) (.inr true))

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBranchPrimitives
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment
open VPVNP.RAMTape
open Structured

variable {K : Type} [DecidableEq K]

/-- Discard the entire bit word in a caller stack. -/
abbrev clearStack (k : K) : Fragment K := erase k

/-- Test emptiness of a public stack and enter one of two fragments with disjoint scratch registers. -/
def ifEmpty (k : K) (zero nonzero : Fragment K) : Fragment K where
  Scratch := zero.Scratch ⊕ nonzero.Scratch
  body := OAI.Computability.BorderVNP.CellMacro.Structured.test (.inl k) (zero.body.onPorts (Sum.map id Sum.inl))
    (nonzero.body.onPorts (Sum.map id Sum.inr)) (nonzero.body.onPorts (Sum.map id Sum.inr))

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellMoveWord
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

/-- Move a word to an empty destination, using two reversals through a private register. -/
def moveWord (src dst : K) : Fragment K where
  Scratch := Unit
  body := Structured.lower (move (.inl src) (.inl dst) (.inr ()))

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellExpressionCall
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage VPVNP.RAMTape

variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A × B → C}

/-- Call a clean pair-input procedure on the row and environment and place its result on the row. -/
def pairCall (p : Procedure (pairCode ca cb) cc f) : Fragment IO :=
  let copyEnv := Fragment.copyWord (.inl IO.env) (.inr p.input)
  let packRow := Fragment.prepend (.inl IO.row) (.inr p.input)
  let call := (Fragment.plain (Structured.lower p.program)).mount (Sum.inr (α := IO))
  let ret := Fragment.moveWord (.inr p.output) (.inl IO.row)
  (copyEnv.seq (packRow.seq (call.seq ret))).hide

/-- A polynomial in the framed input length bounds the call, including register transfers. -/
def pairClock (p : Procedure (pairCode ca cb) cc f) : TimeBound :=
  32 * .variable + 32 + 10 * p.bound

/-- Fixed-depth private expression evaluator, with binary result on the row register. -/
noncomputable def eval (d : ℕ) : Fragment IO := pairCall (Address.machine d).choose

/-- The time bound depends only on the fixed expression depth and the encoded input length. -/
noncomputable def evalClock (d : ℕ) : TimeBound := pairClock (Address.machine d).choose

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellBranchDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage CellSparse

/-- A natural-number equality test represented by a single nonnegative expression. -/
def difference (a b : NatExpr) : NatExpr := .add (.sub a b) (.sub b a)

/-- Word framing of the condition, the true child, and the remaining false child. -/
def branchPayload (cond yes no : List Bool) := codeWord cond ++ (codeWord yes ++ no)

namespace Branch

abbrev Ports := IO ⊕ Unit
abbrev row : Ports := .inl .row
abbrev temp : Ports := .inr ()

/-- Call a child with the temporary stack as its row and the caller's environment and output. -/
def tempPorts : IO → Ports
  | .row => temp
  | .env => .inl .env
  | .out => .inl .out

/-- The visible registers plus the single private word. -/
def work (stream env out tmp : List Bool) : Stacks Ports := Sum.elim (io stream env out) fun _ => tmp

/-- Run the true child on the extracted temporary word, clearing the false child first. -/
def onEqual (child : Fragment IO) : Fragment Ports :=
  (Fragment.split row temp).seq ((Fragment.clearStack row).seq (child.mount tempPorts))

/-- Skip the framed true child, then run the false child directly on the remaining public row. -/
def onDifferent (child : Fragment IO) : Fragment Ports :=
  (Fragment.clearStack temp).seq ((Fragment.split row temp).seq
    ((Fragment.clearStack temp).seq (child.mount Sum.inl)))

/-- A fixed routine running one encoded equality branch with the supplied finite
expression evaluator and recursive child routine. -/
def dispatch (evaluator child : Fragment IO) : Fragment IO :=
  ((Fragment.split row temp).seq ((evaluator.mount tempPorts).seq
    (Fragment.ifEmpty temp (onEqual child) (onDifferent child)))).hide

/-- The additional operations scan the two child words, the condition and its binary value
only a bounded number of times. Exactly one child runtime is charged. -/
def overhead (cond yes no value : List Bool) : ℕ :=
  20*(cond.length + yes.length + no.length + value.length + 3)

end Branch
end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLoopBound
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

def prepBody (b : Bool) : Routine (Fin 2) (Unit ⊕ Unit) :=
  (Routine.push 1 b).followedBy (Routine.push 1 true)

def prepLoop :=
  Routine.popLoop 0 (fun _ => true) (prepBody false) (prepBody true)

def prep : FiniteRoutine (Fin 2) :=
  .ofRoutine ((Routine.push 1 false).followedBy prepLoop)

def two (x y : List Bool) : Stacks (Fin 2) := ![x,y]

def tags : List Bool → List Bool
  | [] => []
  | b :: xs => true :: b :: tags xs

variable {K : Type} [DecidableEq K]

def ports (src : K) : Fin 2 → K ⊕ Bool := ![.inl src,.inr false]
def fieldPorts (dst : K) : FieldDecoder.Port → K ⊕ Bool
  | .input => .inr false
  | .count => .inl dst
  | .scratch => .inr true

def finished (q : FieldDecoder.Phase) := q == .done

/-- Binary source is consumed, destination receives one marker per iteration. -/
def loopBound (src dst : K) : Fragment K where
  Scratch := Bool
  body := (prep.onPorts (ports src)).followedBy
    (.ofStackCode FieldDecoder.code (fieldPorts dst) .tag finished)

def middle (s : Stacks K) (src : K) (xs : List Bool) : Stacks (K ⊕ Bool) :=
  Sum.elim (Function.update s src []) (fun b => if b then [] else FieldDecoder.frame xs.reverse)

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLoopIteration
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Loop

open VPVNP.RAMTape RationalHitting.StackLanguage

/-- Private registers of one active loop, independent of its trip count. -/
inductive Aux where
  | limit | remaining | index | callRow | callEnv | temp
  deriving DecidableEq

instance : Fintype Aux := derive_fintype% _

/-- Local and enclosing ports used by a loop dispatch. -/
abbrev Ports := IO ⊕ Aux

/-- Stack contents at boundaries inside a repeated invocation. -/
structure Frame where
  /-- Compact repeated command body. -/
  row : List Bool
  /-- Encoded enclosing counter list. -/
  env : List Bool
  /-- Emitted instructions in reverse bit order. -/
  out : List Bool
  /-- Expression staging register. -/
  limit : List Bool := []
  /-- Number of outstanding copies, in unary. -/
  remaining : List Bool := []
  /-- Binary ordinal of the current copy. -/
  index : List Bool := []
  /-- Body copy passed to the child. -/
  callRow : List Bool := []
  /-- Lexical environment passed to the child. -/
  callEnv : List Bool := []
  /-- Temporary copy of the index to frame. -/
  temp : List Bool := []

/-- Port interpretation at an actual loop boundary. -/
def Frame.store (f : Frame) : Stacks Ports
  | .inl .row => f.row
  | .inl .env => f.env
  | .inl .out => f.out
  | .inr .limit => f.limit
  | .inr .remaining => f.remaining
  | .inr .index => f.index
  | .inr .callRow => f.callRow
  | .inr .callEnv => f.callEnv
  | .inr .temp => f.temp

/-- Change one named stack, with the remaining contents kept verbatim. -/
def Frame.set (f : Frame) (k : Ports) (w : List Bool) : Frame :=
  match k with
  | .inl .row => {f with row := w}
  | .inl .env => {f with env := w}
  | .inl .out => {f with out := w}
  | .inr .limit => {f with limit := w}
  | .inr .remaining => {f with remaining := w}
  | .inr .index => {f with index := w}
  | .inr .callRow => {f with callRow := w}
  | .inr .callEnv => {f with callEnv := w}
  | .inr .temp => {f with temp := w}

/-- Child port routing at a loop iteration. -/
def childPorts : IO → Ports
  | .row => .inr .callRow
  | .env => .inr .callEnv
  | .out => .inl .out

/-- A complete repeat body, down to deterministic stack instructions. -/
def iteration (child : Fragment IO) : Fragment Ports :=
  (Fragment.copyWord (.inl .row) (.inr .callRow)).seq <|
  (Fragment.copyWord (.inl .env) (.inr .callEnv)).seq <|
  (Fragment.copyWord (.inr .index) (.inr .temp)).seq <|
  (Fragment.prepend (.inr .temp) (.inr .callEnv)).seq <|
  (child.mount childPorts).seq <|
  (Fragment.erase (.inr .callEnv)).seq (Fragment.advance (.inr .index))

/-- The repeat body adds a linear allowance in the copied fields and binary index. -/
def overhead (body env : List Bool) (i : ℕ) : ℕ := 120*(body.length+env.length+i.bits.length+1)+120

end CellMacro.Generator.Loop

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLeafRead
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape RationalHitting.StackLanguage

def reverseOnto {K : Type} (src dst : K) : Fragment K :=
  Fragment.plain (Structured.lower (reverse src dst))

/-- Copy an entire literal instruction from the row to the reversed output stream. -/
def fixedLeaf : Fragment IO := reverseOnto .row .out

abbrev Ports := IO ⊕ Unit
abbrev rowPort : Ports := .inl .row
abbrev outPort : Ports := .inl .out
abbrev countPort : Ports := .inr ()

def state (r e o c : List Bool) : Stacks Ports :=
  Sum.elim (io r e o) fun _ => c

def pushOut (b : Bool) : Fragment Ports :=
  Fragment.plain (.ofRoutine (Routine.push outPort b))

def readHeader : Fragment Ports :=
  (pushOut true).seq ((pushOut true).seq (pushOut false))

def emitRead : Fragment IO :=
  ((loopBound rowPort countPort).seq (readHeader.seq ((reverseOnto countPort outPort).seq (pushOut false)))).hide

/-- Evaluate the address from the row and emit one unary-offset read instruction. -/
def readLeaf (evaluator : Fragment IO) : Fragment IO := evaluator.seq emitRead

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellLeafBit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage CellSparse

abbrev BitInput (d : ℕ) := (Address.Layout d × Address.Layout d) × List ℕ

def literalWord (d : ℕ) (s : BitInput d) : BitWord :=
  ⟨(Op.literal ((Address.eval d (s.1.1,s.2)).testBit (Address.eval d (s.1.2,s.2)))).bits⟩

theorem literalWord_poly (d : ℕ) : Poly (literalWord d) := by
  have hv : Poly (fun s : BitInput d => Address.eval d (s.1.1,s.2)) :=
    (Address.feasible d).comp (show Poly (fun s : BitInput d => (s.1.1,s.2)) by fun_prop)
  have hi : Poly (fun s : BitInput d => Address.eval d (s.1.2,s.2)) :=
    (Address.feasible d).comp (show Poly (fun s : BitInput d => (s.1.2,s.2)) by fun_prop)
  apply (Poly.cond (testBit_poly.comp (hv.pair hi))
    (StackLanguage.Poly.const (BitWord.mk (Op.literal true).bits)) (StackLanguage.Poly.const (BitWord.mk (Op.literal false).bits))).of_eq
  intro s
  dsimp [literalWord]
  cases (Address.eval d (s.1.1,s.2)).testBit (Address.eval d (s.1.2,s.2)) <;> rfl

noncomputable def bitProcedure (d : ℕ) :
    Procedure (pairCode Coding.code Coding.code) BitWord.val (literalWord d) :=
  (literalWord_poly d).some

/-- Evaluate both expressions, select the requested binary digit, and emit its literal instruction. -/
noncomputable def bitLeaf (d : ℕ) : Fragment IO :=
  (pairCall (bitProcedure d)).seq fixedLeaf

/-- A polynomial in the combined binary syntax and lexical environment bounds the entire
instruction emission, regardless of the magnitude of its evaluated bit index. -/
noncomputable def bitClock (d : ℕ) : TimeBound := pairClock (bitProcedure d) + 10

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPacketReader
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

/-- Public input, reverse output, three word-processing registers, and bounded nesting slots. -/
inductive Register where
  | input | output | control | digits | scratch | counter (k : Fin 3)
  deriving DecidableEq, Fintype

/-- Canonical state at a reader boundary. The caller owns the unused counter stacks. -/
def bank (src out : List Bool) (ct : Fin 3 → List Bool) : Store Register
  | .input => src
  | .output => out
  | .counter k => ct k
  | _ => []

/-- Actual per-field bit serialization, preserving the marker and binary terminator. -/
def wire (ns : List ℕ) := CellMacro.Generator.records (ns.map Nat.bits)

@[simp] theorem wire_nil : wire [] = [] := rfl

@[simp] theorem wire_cons (n : ℕ) (ns : List ℕ) :
    wire (n::ns) = true :: (codeWord n.bits ++ wire ns) := rfl

@[simp] theorem wire_append (ns ms : List ℕ) : wire (ns++ms) = wire ns ++ wire ms := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [ih, List.append_assoc]

/-- A program on fixed finite stacks; the declared counter slots are its only additional
clean-register requirements. The output accumulator and unread suffix may have any length. -/
structure Reader {α : Type} (src dst : α → List Bool) (clean : Finset (Fin 3)) where
  /-- Static finite program. -/
  program : Program Register
  /-- Absolute factor in its quadratic prefix-length clock. -/
  scale : ℕ
  /-- Exact operational behavior on any correctly serialized prefix. -/
  runs (a : α) (rest out : List Bool) (ct : Fin 3 → List Bool) (h : ∀ k ∈ clean, ct k = []) :
    ∃ c ≤ scale * ((src a).length+1)^2,
      Runs program (bank (src a ++ rest) out ct) (bank rest ((dst a).reverse ++ out) ct) c

namespace Reader

variable {α β : Type} {src dst src' dst' : α → List Bool} {K L : Finset (Fin 3)}

/-- Transport both physical encodings by pointwise equality. -/
def castCode (p : Reader src dst K) (hs : ∀ a, src a = src' a) (hd : ∀ a, dst a = dst' a) :
    Reader src' dst' K :=
  ⟨p.program,p.scale,fun a rest out ct h => by simpa only [← hs a, ← hd a] using p.runs a rest out ct h⟩

/-- Use a verified physical routine on a component of a structured payload. -/
def on (p : Reader src dst K) (f : β → α) : Reader (src ∘ f) (dst ∘ f) K :=
  ⟨p.program,p.scale,fun b => p.runs (f b)⟩

/-- Two consecutive prefix readers emit their outputs in chronological order. -/
def followed (p : Reader src dst K) (q : Reader src' dst' L) :
    Reader (fun a => src a ++ src' a) (fun a => dst a ++ dst' a) (K ∪ L) where
  program := .seq p.program q.program
  scale := p.scale+q.scale
  runs a rest out ct h := by
    obtain ⟨u,hu,ru⟩ := p.runs a (src' a ++ rest) out ct (fun k hk => h k (Finset.mem_union_left _ hk))
    obtain ⟨v,hv,rv⟩ := q.runs a rest ((dst a).reverse ++ out) ct (fun k hk => h k (Finset.mem_union_right _ hk))
    refine ⟨v+u,?_,?_⟩
    · simp only [List.length_append, Nat.add_mul]
      have hp := Nat.mul_le_mul_left p.scale (Nat.pow_le_pow_left (show (src a).length+1 ≤ (src a).length+(src' a).length+1 by omega) 2)
      have hq := Nat.mul_le_mul_left q.scale (Nat.pow_le_pow_left (show (src' a).length+1 ≤ (src a).length+(src' a).length+1 by omega) 2)
      omega
    · simpa only [List.append_assoc, List.reverse_append] using Runs.seq ru rv

/-- Emit a finite constant while leaving the input untouched. -/
def literal (w : List Bool) : Reader (fun _ : α => []) (fun _ => w) ∅ where
  program := pushWord .output w.reverse
  scale := w.length+1
  runs a rest out ct _ := by
    refine ⟨w.length+1,by simp,?_⟩
    have hr := pushWord_runs Register.output w.reverse (bank rest out ct)
    have he : Function.update (bank rest out ct) Register.output (w.reverse ++ out) = bank rest (w.reverse ++ out) ct := by
      funext k; cases k <;> rfl
    simpa only [List.nil_append, List.length_reverse, he, bank] using hr

/-- Strengthening the clean-counter precondition reuses the identical program and clock. -/
def reserve (p : Reader src dst K) (h : K ⊆ L) : Reader src dst L :=
  ⟨p.program,p.scale,fun a rest out ct hc => p.runs a rest out ct (fun k hk => hc k (h hk))⟩

end Reader

/-- A static expansion of each output symbol; a product or list frame adds one quote layer. -/
abbrev Emit := Bool → List Bool

/-- Push one CQF quote layer inside the current output-bit expansion. -/
def underQuote (emit : Emit) (b : Bool) : List Bool := emit true ++ emit b

/-- Translate the first component of a CQF pair and its delimiter at the parent quote depth. -/
theorem flatMap_quote (emit : Emit) (w : List Bool) :
    (quoteBits w).flatMap emit = w.flatMap (underQuote emit) ++ emit false := by
  induction w with
  | nil => simp
  | cons b bs ih => simp [ih, underQuote, List.append_assoc]

/-- Complete records as a list of nonempty prefixes have at least one bit per element. -/
theorem length_le_flat {α : Type} (src : α → List Bool) (xs : List α)
    (hp : ∀ x, 0 < (src x).length) : xs.length ≤ (xs.flatMap src).length := by
  induction xs with
  | nil => rfl
  | cons a «as» ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := hp a
    omega

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellPrivateProcedure
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.PrivateProcedure

open VPVNP.RAMTape ExactQuantumFactoring.BitStackProgram

variable {K : Type} [DecidableEq K]

/-- Compile a deterministic Boolean-stack program to a finite native instruction table. -/
def lower : Program K → FiniteRoutine K
  | .skip => .ret
  | .push k b => .ofRoutine (.push k b)
  | .seq p q => (lower p).followedBy (lower q)
  | .cases k p q r => .ofRoutine (Routine.popCase k (lower p).body (lower q).body (lower r).body)
  | .loop k p q => .ofRoutine (Routine.popLoop k (fun _ => true) (lower p).body (lower q).body)

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool} {f : A → B}

/-- Run the procedure using its own finite registers and replace one public argument word with its result. -/
def call (p : Procedure ea eb f) (port : K) : Fragment K :=
  let enter := Fragment.moveWord (.inl port) (.inr p.input)
  let body := (Fragment.plain (lower p.program)).mount (Sum.inr (α := K))
  let leave := Fragment.moveWord (.inr p.output) (.inl port)
  (enter.seq (body.seq leave)).hide

end CellMacro.Generator.PrivateProcedure

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactNative
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.BurstRAM TeamPrivateTape

/-- The real preparation machine uses the framed-input decoder before the fixed generator. -/
def frontend (generate : Fragment IO) : Fragment IO :=
  prepare (CompactFrame.decode IO.env IO.row) generate

/-- Total stack-clock allowance before simulating with two native transitions per step. -/
def stackClock (n : ℕ) := n^25 / 2

/-- Inclusive private transition limit, with a final fuel tick for observing halt. -/
def nativeClock (n : ℕ) := n^25+1

/-- The fixed set of tape heads, including generator work stacks. -/
abbrev tapeCount (generate : Fragment IO) := Fintype.card (IO ⊕ (frontend generate).Scratch)

/-- Physical tape numbering of the finite private implementation. -/
noncomputable def tapePorts (generate : Fragment IO) := Fintype.equivFin (IO ⊕ (frontend generate).Scratch)

/-- Finite symbol-level tape table for the complete compact-input machine. -/
noncomputable def tapeTable (generate : Fragment IO) :=
  CellMacro.StackTape.table (tapePorts generate) (program (frontend generate)) (negative (frontend generate))

/-- Initial control of the compiled private routine. -/
def entry (generate : Fragment IO) : CellMacro.StackTape.Control (Label (frontend generate)) (tapeCount generate) :=
  .ready (.inl (frontend generate).body.body.entry)

/-- The runtime bit planes receive the actual concatenation of the burst's little-endian words. -/
noncomputable def inputTracks {w : ℕ} (generate : Fragment IO) (words : List (Word w)) :=
  tracks CellDispatch.PrivateCell.alphabet (input none some (tapePorts generate (.inl .env))
    (TeamPrivateCall.inputBits words))

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellMacro.Generator VPVNP.BurstRAM TeamPrivateTape CellDispatch

/-- Distinct clocked native outcomes of the full decoder, generator and interpreter. -/
noncomputable def choices {w : ℕ} (gen : Fragment IO) (n : ℕ) (words : List (Word w)) :
    Finset Outcome :=
  TeamPrivateCall.outcomes (trackTable PrivateCell.alphabet (tapeTable gen)) (nativeClock n)
    (entry gen) (inputTracks gen words)

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISACompactPacketSeed
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator VPVNP.RAMTape

/-- One additional private stack holds the typed packet and then the reversed boundary bits. -/
abbrev Port := IO ⊕ Unit

/-- State of the four exposed stacks during private packet preparation. -/
def bank (r e o spare : List Bool) : Stacks Port := Sum.elim (io r e o) (fun _ => spare)

/-- The bit stack decoded by the input loader. -/
abbrev row : Port := .inl .row
/-- Lexical environment or temporarily the translated command list. -/
abbrev env : Port := .inl .env
/-- The reversed stream under construction. -/
abbrev out : Port := .inl .out
/-- Temporary stack privately reused after translation. -/
abbrev scratch : Port := .inr ()

def emitBit (b : Bool) := (Routine.push out false).followedBy (Routine.push out b)

/-- Emit the reverse binary stream for the remaining literal instructions, paying one pop
and two pushes per input bit. -/
def emitLiterals : FiniteRoutine Port := .ofRoutine
  (Routine.popLoop scratch (fun _ => true) (emitBit false) (emitBit true))

/-- Both source-order recovery and literal emission are local to the private machine. -/
def seed : Fragment Port := Fragment.plain
  ((VPVNP.EvaluatorRadixDivision.reverseOnto row scratch).followedBy emitLiterals)

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellAddressLength
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The largest lexical index stored as a unary field of an address expression. -/
def NatExpr.lexical : NatExpr → ℕ
  | .lit _ => 0
  | .index i => i
  | .add a b | .mul a b | .sub a b => max a.lexical b.lexical

/-- The largest lexical index referenced anywhere in a compact command tree. -/
def Stmt.lexical : Stmt → ℕ
  | .nil | .fixed _ => 0
  | .read a => a.lexical
  | .bit a b => max a.lexical b.lexical
  | .seq s t => max s.lexical t.lexical
  | .loop a s => max a.lexical s.lexical
  | .ifEq a b s t => max (max a.lexical b.lexical) (max s.lexical t.lexical)

end CellSparse

namespace CellMacro.Address

open CellSparse RationalHitting.StackLanguage

end CellMacro.Address

namespace CellMacro.Generator

open CellSparse

/-- Testing equality does not increase the largest referenced lexical index. -/
@[simp] theorem difference_lexical (a b : NatExpr) :
    (difference a b).lexical = max a.lexical b.lexical := by simp [difference, NatExpr.lexical, max_comm]

/-- Testing equality preserves the largest numerical field. -/
@[simp] theorem difference_field (a b : NatExpr) :
    (difference a b).field = max a.field b.field := by simp [difference, NatExpr.field, max_comm]

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellVisitClock
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting RationalHitting.StackLanguage

/-- Binary width available to one visit. Lexical variable indices use unary fields. -/
def visitWidth (M U J : ℕ) := 1+M.size+U.size+J

/-- Size multiplier for a two-expression record and its lexical environment. -/
def visitScale (d h : ℕ) := 6*64^(d+1)+3*h+4

/-- A common time polynomial in the binary width, fixed before any actual command is read. -/
noncomputable def visitClock (d h : ℕ) : TimeBound :=
  (.variable + evalClock d + bitClock d).comp (.const (visitScale d h) * .variable)

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellSerializedLength
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage

/-- Concatenating two command directories concatenates their framed streams. -/
theorem records_append (s t : List (List Bool)) : records (s++t) = records s ++ records t := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [records, ih]

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.CellCQFTabStepCost
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → ℕ → β}

theorem meter_listCons (e : β → List Bool) (b : β) (bs : List β) :
    (listCons e).meter (b,bs) ≤ 3*((prodCode e (listCode e) (b,bs)).length+1) := by
  have ht := (listCons e).cost_le_bound (b,bs)
  change _ ≤ (Polynomial.C (2:ℕ)).eval _ at ht
  rw [Polynomial.eval_C] at ht
  simp only [meter,prodCode,pairBits_length,listCode_length_cons]
  omega

theorem meter_unarySuccessor (i : ℕ) : unarySuccessor.meter i ≤ 3*(i+1) := by
  have ht := unarySuccessor.cost_le_bound i
  change _ ≤ (1 : Polynomial ℕ).eval _ at ht
  rw [Polynomial.eval_one] at ht
  simp only [meter,unaryCode,List.length_replicate]; omega

/-- Only the actual user-supplied body is invoked. Its input is the original
environment and current unary index; prefix construction and projection cost
linearly in the sizes of that prefix, environment, and new row. -/
theorem meter_tabStepP (p : Procedure (prodCode unaryCode ea) eb (fun x => f x.2 x.1)) (i : ℕ) (a : α) (ys : List β) :
    (tabStepP p).meter (i,a,ys) ≤ 10^46*(p.meter (i,a) + (listCode eb ys).length + 1) := by
  let lc := listCode eb
  let ctx := prodCode ea lc
  let idx := first unaryCode ctx
  let rest := second unaryCode ctx
  let env := (first ea lc).comp rest
  let prev := (second ea lc).comp rest
  let inp := idx.pair env
  let child := p.comp inp
  let pairList := child.pair prev
  let cons := (listCons eb).comp pairList
  let inner := env.pair cons
  let succ := unarySuccessor.comp idx
  let z := (i,a,ys)
  have hidx := meter_first unaryCode ctx z
  have hrest := meter_second unaryCode ctx z
  have hen := meter_comp (first ea lc) rest z
  have hen' := meter_first ea lc (a,ys)
  have hprev := meter_comp (second ea lc) rest z
  have hprev' := meter_second ea lc (a,ys)
  have hi := meter_pair idx env z
  have hp := meter_comp p inp z
  have hpl := meter_pair child prev z
  have hl := meter_comp (listCons eb) pairList z
  have hl' := meter_listCons eb (f a i) ys
  have hinner := meter_pair env cons z
  have hsucc := meter_comp unarySuccessor idx z
  have hsucc' := meter_unarySuccessor i
  have htop := meter_pair succ inner z
  have hw := p.words_le_meter (i,a)
  change (succ.pair inner).meter z ≤ _
  change idx.meter z ≤ _ at hidx
  change rest.meter z ≤ _ at hrest
  change env.meter z ≤ 6*(rest.meter z+(first ea lc).meter (a,ys)) at hen
  change prev.meter z ≤ 6*(rest.meter z+(second ea lc).meter (a,ys)) at hprev
  change inp.meter z ≤ _ at hi
  change child.meter z ≤ 6*(inp.meter z+p.meter (i,a)) at hp
  change pairList.meter z ≤ _ at hpl
  change cons.meter z ≤ 6*(pairList.meter z+(listCons eb).meter (f a i,ys)) at hl
  change inner.meter z ≤ _ at hinner
  change succ.meter z ≤ 6*(idx.meter z+unarySuccessor.meter i) at hsucc
  simp only [z,ctx,lc,prodCode,pairBits_length,unaryCode,List.length_replicate] at *
  omega

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  meter_tabStepP)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI.Computability.BorderVNP.CellCQFMeasured
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {I A B C : Type} {ea : A → List Bool} {eb : B → List Bool} {ec : C → List Bool}
variable {f : A → B} {g : B → C}

/-- A single fixed coefficient bounds every actual call in this family. -/
def Measured (s : I → ℕ) (d : ℕ) (p : Procedure ea eb f) (arg : I → A) : Prop :=
  ∃ K : ℕ, ∀ x, p.meter (arg x) ≤ K*(s x+1)^d

/-- The output word grows by at most one bit per transition in the actual clean run. -/
theorem output_le_cost (p : Procedure ea eb f) (a : A) : (eb (f a)).length ≤ (ea a).length+p.cost a := by
  have h := (p.ticks_cost a).length_le p.output
  simp only [singletonStore,Function.update_self] at h
  by_cases he : p.output = p.input
  · simpa only [he,Function.update_self] using h
  · simp only [Function.update_of_ne he,List.length_nil,Nat.zero_add] at h
    omega

/-- Bound the full call charge, including input and output lengths, at the degree of the
concrete primitive applied to its actual input encoding. -/
theorem Measured.of_degree (s : I → ℕ) (d : ℕ) (hd : 0 < d) (p : Procedure ea eb f) (arg : I → A)
    (hg : p.bound.natDegree ≤ d) {H : ℕ} (hlen : ∀ x, (ea (arg x)).length+1 ≤ H*(s x+1)) :
    Measured s d p arg := by
  refine ⟨(2*p.bound.eval 1+2)*H^d,fun x => ?_⟩
  have h := p.cost_pow (arg x) hg
  have ho := output_le_cost p (arg x)
  let n := (ea (arg x)).length
  have hbase : n+1 ≤ (n+1)^d := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (Nat.zero_lt_succ n) (show 1 ≤ d from hd))
  have hsize := Nat.pow_le_pow_left (hlen x) d
  rw [Nat.mul_pow] at hsize
  have hscaled := Nat.mul_le_mul_left (2*p.bound.eval 1+2) hsize
  rw [Nat.add_mul,Nat.mul_assoc] at hscaled
  unfold meter
  dsimp only [n] at hbase
  rw [Nat.mul_assoc]
  have hh : 2*(p.bound.eval 1*((ea (arg x)).length+1)^d) + 2*((ea (arg x)).length+1)^d ≤
      (2*p.bound.eval 1+2)*(H^d*(s x+1)^d) := by
    simpa only [Nat.add_mul, Nat.mul_assoc] using hscaled
  omega

/-- Two installed calls with the same physical size parameter preserve their clock degree. -/
theorem Measured.comp {s : I → ℕ} {d : ℕ} (p : Procedure ea eb f) (q : Procedure eb ec g)
    (arg : I → A) (hp : Measured s d p arg) (hq : Measured s d q (fun x => f (arg x))) :
    Measured s d (q.comp p) arg := by
  obtain ⟨P,hp⟩ := hp
  obtain ⟨Q,hq⟩ := hq
  refine ⟨6*(P+Q),fun x => (meter_comp q p (arg x)).trans ?_⟩
  rw [Nat.mul_assoc,Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (hp x) (hq x))

/-- Capturing two computed fields shares the clock degree of the two subcalls. -/
theorem Measured.pair {s : I → ℕ} {d : ℕ} {h : A → C} (p : Procedure ea eb f) (q : Procedure ea ec h)
    (arg : I → A) (hp : Measured s d p arg) (hq : Measured s d q arg) :
    Measured s d (p.pair q) arg := by
  obtain ⟨P,hp⟩ := hp
  obtain ⟨Q,hq⟩ := hq
  refine ⟨(2*10^9)*(P+Q),fun x => (meter_pair p q (arg x)).trans ?_⟩
  rw [Nat.mul_assoc (2*10^9) (P+Q),Nat.add_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (hp x) (hq x))

/-- Semantic rewriting of a fixed program is transparent to the measured charge. -/
@[simp] theorem Measured.congrFun {s : I → ℕ} {d : ℕ} {h : A → B}
    (p : Procedure ea eb f) (eqn : ∀ a, f a = h a) (arg : I → A) :
    Measured s d (p.congrFun eqn) arg ↔ Measured s d p arg := by
  simp only [Measured,meter_congrFun]

/-- Apply a measured routine to a family of actual arguments whose physical sizes
are bounded linearly by the caller's size parameter. -/
theorem Measured.reparam {J : Type} {s : I → ℕ} {t : J → ℕ} {d : ℕ}
    {p : Procedure ea eb f} {arg : I → A} (hp : Measured s d p arg) (u : J → I)
    {H : ℕ} (hu : ∀ j, s (u j)+1 ≤ H*(t j+1)) :
    Measured t d p (fun j => arg (u j)) := by
  obtain ⟨K,hK⟩ := hp
  refine ⟨K*H^d,fun j => (hK (u j)).trans ?_⟩
  have h := Nat.mul_le_mul_left K (Nat.pow_le_pow_left (hu j) d)
  simpa only [Nat.mul_pow,Nat.mul_assoc] using h

/-- A clock bound is monotone in its natural exponent. -/
theorem Measured.enlarge {s : I → ℕ} {d e : ℕ} {p : Procedure ea eb f} {arg : I → A}
    (hp : Measured s d p arg) (h : d ≤ e) : Measured s e p arg := by
  obtain ⟨K,hK⟩ := hp
  exact ⟨K,fun x => (hK x).trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by omega) h))⟩

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  Measured
  output_le_cost
  Measured.of_degree
  Measured.comp
  Measured.pair
  Measured.congrFun
  Measured.reparam
  Measured.enlarge)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end

-- OAI.Computability.BorderVNP.CellCQFPrimitiveCosts
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackProcedure

open _root_.OAI.ExactQuantumFactoring _root_.OAI.ExactQuantumFactoring.BitStackProgram
open _root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure

variable {α : Type}

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

/-- Actual clean-run time for `unaryToBits` at degree 2 of its input encoding length. -/
theorem cost_unaryToBits (x : ℕ) :
    unaryToBits.cost x ≤ unaryToBits.bound.eval 1*((unaryCode x).length+1)^2 :=
  cost_pow _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@(let za := (@_root_.Polynomial.{0} Nat (@_root_.Nat.instSemiring)); let zb := (@_root_.HAdd.hAdd.{0, 0, 0} (@za) (@za) (@za) (@_root_.instHAdd.{0} (@za) (@_root_.Polynomial.instAdd.{0} Nat (@_root_.Nat.instSemiring))));
            let zc := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound Nat); let zd := (@_root_.Prod.{0, 0} Nat Nat); let ze := (@zc (@zd) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode)); let zf := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.prodCode Nat Nat);
            let zg := (@zf ((@(fun («n» : Nat) => (@_root_.List.replicate.{0} Bool (@«n») (@_root_.Bool.true)))) :) (@_root_.Nat.bits)); let zh := (@_root_.Prod.mk.{0, 0} Nat Nat); let zi := (@_root_.id.{1} Nat); let zj := (@_root_.OfNat.ofNat.{0} Nat); let zk := (@zj (nat_lit 0) (@_root_.instOfNatNat (nat_lit 0)));
            let zl := (@(fun (_pt_v3 : Nat) => (@zk))); let zm := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.identity Nat (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode));
            let zn := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.constant Nat Nat (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@_root_.Nat.bits) (@zk));
            let zo := (@ze (@zg) ((@(fun («a» : Nat) => (@zh (@zi (@«a»)) (@zk)))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.pair Nat Nat Nat (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@_root_.Nat.bits) (@zi) ((@zl) :) (@zm) (@zn)));
            let zp := (@_root_.HMul.hMul.{0, 0, 0} (@za) (@za) (@za) (@_root_.instHMul.{0} (@za) (@_root_.Polynomial.instMul.{0} Nat (@_root_.Nat.instSemiring)))); let zq := (@_root_.Semiring.toNonAssocSemiring.{0} Nat (@_root_.Nat.instSemiring));
            let zr := (@_root_.Semiring.toNonAssocSemiring.{0} (@za) (@_root_.Polynomial.semiring.{0} Nat (@_root_.Nat.instSemiring)));
            let zs := (@_root_.DFunLike.coe.{1, 1, 1} (@_root_.RingHom.{0, 0} Nat (@za) (@zq) (@zr)) Nat ((@(fun (_pt_v4 : Nat) => (@za))) :) (@_root_.RingHom.instFunLike.{0, 0} Nat (@za) (@zq) (@zr)) (@_root_.Polynomial.C.{0} Nat (@_root_.Nat.instSemiring))); let zt := (@zj (nat_lit 4) (@_root_.instOfNatNat (nat_lit 4)));
            let zu := (@zs (@zt)); let zv := (@zp (@zu)); let zw := (@_root_.Polynomial.X.{0} Nat (@_root_.Nat.instSemiring)); let zx := (@zb (@zw)); let zy := (@zx (@zo)); let zz := (@zv (@zy)); let zA := (@zj (nat_lit 2) (@_root_.instOfNatNat (nat_lit 2))); let zB := (@zs (@zA)); let zC := (@zb (@zz) (@zB));
            let zD := (@_root_.Polynomial.comp.{0} Nat (@_root_.Nat.instSemiring)); let zE := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zd)); let zF := (@_root_.Prod.fst.{0, 0} Nat Nat); let zG := (@_root_.Prod.snd.{0, 0} Nat Nat);
            let zH := (@_root_.OfNat.ofNat.{0} (@za) (nat_lit 1) (@_root_.One.toOfNat1.{0} (@za) (@_root_.Polynomial.instOne.{0} Nat (@_root_.Nat.instSemiring)))); let zI := (@zx (@zH));
            let zJ := (@zE Nat (@zg) (@_root_.Nat.bits) ((@(fun («x» : (@zd)) => (@_root_.Nat.iterate.{1} Nat (@_root_.Nat.succ) (@zF (@«x»)) (@zG (@«x»))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.iterate Nat (@_root_.Nat.bits) (@_root_.Nat.succ) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.successor) (@zI) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.unaryToBits._proof_2)));
            let zK := (@zj (nat_lit 1) (@_root_.instOfNatNat (nat_lit 1))); let zL := (@zf (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode)); let zM := (@zL (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode));
            let zN := (@ze (@zM) ((@(fun (_pt_v6 : Nat) => (@zh (@_pt_v6) (@_pt_v6)))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.duplicate Nat (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode))); let zO := (@zx (@zN)); let zP := (@zv (@zO)); let zQ := (@zb (@zP) (@zB)); let zR := (@zE (@zd));
            let zS := (@zR (@zM)); let zT := (@zL (@_root_.Nat.bits));
            let zU := (@zS (@zT) ((@(fun (_pt_v7 : (@zd)) => (@zh (@zi (@zF (@_pt_v7))) (@zl (@zG (@_pt_v7)))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.parallel Nat Nat Nat (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zi) Nat (@_root_.Nat.bits) ((@zl) :) (@zm) (@zn)));
            let zV := (@zj (nat_lit 14) (@_root_.instOfNatNat (nat_lit 14))); let zW := (@zs (@zV)); let zX := (@zp (@zW) (@zw)); let zY := (@StackProcedure.DegreeCertificate.add (@zX)); let zZ := (@zj (nat_lit 8) (@_root_.instOfNatNat (nat_lit 8))); let zba := (@zs (@zZ));
            let zbb := (@StackProcedure.DegreeCertificate.mul (@zW) (@zw) (@zk) (@zK) (@StackProcedure.DegreeCertificate.c (@zV)) (@StackProcedure.DegreeCertificate.x)); let zbc := (@StackProcedure.DegreeCertificate.c (@zZ)); let zbd := (@zY (@zba) (@zK) (@zk) (@zbb) (@zbc)); let zbe := (@StackProcedure.DegreeCertificate.mul (@zu));
            let zbf := (@StackProcedure.DegreeCertificate.c (@zt)); let zbg := (@StackProcedure.DegreeCertificate.add (@zw)); let zbh := (@zbg (@zN) (@zK) (@zK) (@StackProcedure.DegreeCertificate.x) (@zbd)); let zbi := (@StackProcedure.DegreeCertificate.c (@zA));
            let zbj := (@zf (@_root_.Nat.bits) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode)); let zbk := (@zS (@zbj)); let zbl := (@_root_.Function.comp.{1, 1, 1} (@zd) (@zd) (@zd)); let zbm := (@(fun (_pt_v8 : (@zd)) => (@zh (@zl (@zF (@_pt_v8))) (@zG (@_pt_v8))))); let zbn := (@_root_.Prod.swap.{0, 0} Nat Nat);
            let zbo := (@(fun (_pt_v9 : (@zd)) => (@zh (@zi (@zF (@_pt_v9))) (@zG (@_pt_v9))))); let zbp := (@zbl (@zbn) ((@zbo) :)); let zbq := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.comp (@zd) (@zd) (@zd) (@zM) (@zM));
            let zbr := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.left Nat Nat Nat (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode)); let zbs := (@zbr (@_root_.Nat.bits) ((@zl) :) (@zn) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode));
            let zbt := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.swap Nat Nat); let zbu := (@zbt (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode));
            let zbv := (@zbr (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zi) (@zm) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode)); let zbw := (@zbq (@zM) ((@zbo) :) (@zbn) (@zbu) (@zbv)); let zbx := (@zbk (@zbl ((@zbm) :) (@zbp)) (@zbq (@zbj) (@zbp) ((@zbm) :) (@zbs) (@zbw))); let zby := (@zx (@zbx));
            let zbz := (@zv (@zby)); let zbA := (@zb (@zbz) (@zB)); let zbB := (@zR (@zbj) (@zT) (@zbn) (@zbt (@_root_.Nat.bits) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode))); let zbC := (@zS (@zM)); let zbD := (@zbC (@zbp) (@zbw)); let zbE := (@zx (@zbD)); let zbF := (@zv (@zbE)); let zbG := (@zb (@zbF) (@zB));
            let zbH := (@zbk ((@zbm) :) (@zbs)); let zbI := (@zbC ((@zbo) :) (@zbv)); let zbJ := (@zx (@zbI)); let zbK := (@zv (@zbJ)); let zbL := (@zb (@zbK) (@zB)); let zbM := (@zbC (@zbn) (@zbu)); let zbN := (@zb (@zX)); let zbO := (@zp (@zba)); let zbP := (@zc Nat);
            let zbQ := (@zbP (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode)); let zbR := (@zbQ (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zi) (@zm)); let zbS := (@zbO (@zbR)); let zbT := (@zj (nat_lit 11) (@_root_.instOfNatNat (nat_lit 11))); let zbU := (@zs (@zbT));
            let zbV := (@StackProcedure.DegreeCertificate.mul (@zba)); let zbW := (@StackProcedure.DegreeCertificate.numeral (nat_lit 1)); let zbX := (@StackProcedure.DegreeCertificate.c (@zbT));
            let zbY := (@StackProcedure.DegreeCertificate.add (@zbN (@zbS)) (@zbU) (@zK) (@zk) (@zY (@zbS) (@zK) (@zk) (@zbb) (@zbV (@zbR) (@zk) (@zk) (@zbc) (@zbW))) (@zbX)); let zbZ := (@zbg (@zbI) (@zK) (@zK) (@StackProcedure.DegreeCertificate.x) (@zbY)); let zca := (@zj (nat_lit 7) (@_root_.instOfNatNat (nat_lit 7)));
            let zcb := (@zs (@zca)); let zcc := (@StackProcedure.DegreeCertificate.add (@zp (@zcb) (@zw)) (@zbU) (@zK) (@zk) (@StackProcedure.DegreeCertificate.mul (@zcb) (@zw) (@zk) (@zK) (@StackProcedure.DegreeCertificate.c (@zca)) (@StackProcedure.DegreeCertificate.x)) (@zbX));
            let zcd := (@StackProcedure.DegreeCertificate.add (@zb (@zbI) (@zbL)) (@zD (@zbM) (@zbJ)) (@zK) (@zK) (@StackProcedure.DegreeCertificate.add (@zbI) (@zbL) (@zK) (@zK) (@zbY) (@StackProcedure.DegreeCertificate.add (@zbK) (@zB) (@zK) (@zk) (@zbe (@zbJ) (@zk) (@zK) (@zbf) (@zbZ)) (@zbi))) (@StackProcedure.DegreeCertificate.comp (@zbM) (@zbJ) (@zK) (@zK) (@zcc) (@zbZ)));
            let zce := (@zbg (@zbD) (@zK) (@zK) (@StackProcedure.DegreeCertificate.x) (@zcd)); let zcf := (@zbQ (@_root_.Nat.bits) ((@zl) :) (@zn)); let zcg := (@zbO (@zcf)); let zch := (@_root_.HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@_root_.instHAdd.{0} Nat (@_root_.instAddNat)) (@_root_.List.length.{0} Bool (@_root_.Nat.bits (@zk))) (@zA));
            let zci := (@StackProcedure.DegreeCertificate.add (@zb (@zbD) (@zbG)) (@zD (@zbH) (@zbE)) (@zK) (@zK) (@StackProcedure.DegreeCertificate.add (@zbD) (@zbG) (@zK) (@zK) (@zcd) (@StackProcedure.DegreeCertificate.add (@zbF) (@zB) (@zK) (@zk) (@zbe (@zbE) (@zk) (@zK) (@zbf) (@zce)) (@zbi))) (@StackProcedure.DegreeCertificate.comp (@zbH) (@zbE) (@zK) (@zK) (@StackProcedure.DegreeCertificate.add (@zbN (@zcg)) (@zbU) (@zK) (@zk) (@zY (@zcg) (@zK) (@zK) (@zbb) (@zbV (@zcf) (@zk) (@zK) (@zbc) (@StackProcedure.DegreeCertificate.add (@zp (@zB) (@zw)) (@zs (@zch)) (@zK) (@zk) (@StackProcedure.DegreeCertificate.mul (@zB) (@zw) (@zk) (@zK) (@zbi) (@StackProcedure.DegreeCertificate.x)) (@StackProcedure.DegreeCertificate.c (@zch))))) (@zbX)) (@zce)));
            let zcj := (@zbg (@zbx) (@zK) (@zK) (@StackProcedure.DegreeCertificate.x) (@zci));
            let zck := (@StackProcedure.DegreeCertificate.add (@zb (@zN) (@zQ)) (@zD (@zU) (@zO)) (@zK) (@zK) (@StackProcedure.DegreeCertificate.add (@zN) (@zQ) (@zK) (@zK) (@zbd) (@StackProcedure.DegreeCertificate.add (@zP) (@zB) (@zK) (@zk) (@zbe (@zO) (@zk) (@zK) (@zbf) (@zbh)) (@zbi))) (@StackProcedure.DegreeCertificate.comp (@zU) (@zO) (@zK) (@zK) (@StackProcedure.DegreeCertificate.add (@zb (@zbx) (@zbA)) (@zD (@zbB) (@zby)) (@zK) (@zK) (@StackProcedure.DegreeCertificate.add (@zbx) (@zbA) (@zK) (@zK) (@zci) (@StackProcedure.DegreeCertificate.add (@zbz) (@zB) (@zK) (@zk) (@zbe (@zby) (@zk) (@zK) (@zbf) (@zcj)) (@zbi))) (@StackProcedure.DegreeCertificate.comp (@zbB) (@zby) (@zK) (@zK) (@zcc) (@zcj))) (@zbh)));
            let zcl := (@zbg (@zo) (@zK) (@zK) (@StackProcedure.DegreeCertificate.x) (@zck)); let zcm := (@zp (@zbU) (@zw)); let zcn := (@zbP (@_root_.Nat.bits) (@_root_.Nat.bits) (@_root_.Nat.succ));
            let zco := (@zcn (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.inplace Nat (@_root_.Nat.bits) (@_root_.Nat.succ) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.successor))); let zcp := (@zD (@zco) (@zI)); let zcq := (@zb (@zcp) (@zH)); let zcr := (@zp (@zw) (@zcq));
            let zcs := (@zj (nat_lit 9) (@_root_.instOfNatNat (nat_lit 9))); let zct := (@zbO (@zw)); let zcu := (@zj (nat_lit 5) (@_root_.instOfNatNat (nat_lit 5))); let zcv := (@zs (@zcu)); let zcw := (@zcn (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.successor)); let zcx := (@zp (@zcv) (@zcw));
            let zcy := (@zj (nat_lit 6) (@_root_.instOfNatNat (nat_lit 6))); let zcz := (@zs (@zcy)); let zcA := (@StackProcedure.DegreeCertificate.c (@zcy));
            (@StackProcedure.DegreeCertificate.add (@zb (@zo) (@zC)) (@zD (@zJ) (@zy)) (@zK) (@zA) (@StackProcedure.DegreeCertificate.add (@zo) (@zC) (@zK) (@zK) (@zck) (@StackProcedure.DegreeCertificate.add (@zz) (@zB) (@zK) (@zk) (@zbe (@zy) (@zk) (@zK) (@zbf) (@zcl)) (@zbi))) (@StackProcedure.DegreeCertificate.comp (@zJ) (@zy) (@zA) (@zK) (@StackProcedure.DegreeCertificate.add (@zb (@zcm) (@zcr)) (@zs (@zcs)) (@zA) (@zk) (@StackProcedure.DegreeCertificate.add (@zcm) (@zcr) (@zK) (@zA) (@StackProcedure.DegreeCertificate.mul (@zbU) (@zw) (@zk) (@zK) (@zbX) (@StackProcedure.DegreeCertificate.x)) (@StackProcedure.DegreeCertificate.mul (@zw) (@zcq) (@zK) (@zK) (@StackProcedure.DegreeCertificate.x) (@StackProcedure.DegreeCertificate.add (@zcp) (@zH) (@zK) (@zk) (@StackProcedure.DegreeCertificate.comp (@zco) (@zI) (@zK) (@zK) (@StackProcedure.DegreeCertificate.add (@zb (@zct) (@zcx)) (@zu) (@zK) (@zk) (@StackProcedure.DegreeCertificate.add (@zct) (@zcx) (@zK) (@zK) (@zbV (@zw) (@zk) (@zK) (@zbc) (@StackProcedure.DegreeCertificate.x)) (@StackProcedure.DegreeCertificate.mul (@zcv) (@zcw) (@zk) (@zK) (@StackProcedure.DegreeCertificate.c (@zcu)) (@StackProcedure.DegreeCertificate.add (@zp (@zcz) (@zw)) (@zcz) (@zK) (@zk) (@StackProcedure.DegreeCertificate.mul (@zcz) (@zw) (@zk) (@zK) (@zcA) (@StackProcedure.DegreeCertificate.x)) (@zcA)))) (@zbf)) (@zbg (@zH) (@zK) (@zk) (@StackProcedure.DegreeCertificate.x) (@zbW))) (@zbW)))) (@StackProcedure.DegreeCertificate.c (@zcs))) (@zcl)))))))

/-- Actual clean-run time for `listReverse` at degree 2 of its input encoding length. -/
theorem cost_listReverse (ea : α → List Bool) (d : α) (x : List α) :
    (listReverse ea d).cost x ≤ (listReverse ea d).bound.eval 1*((listCode ea x).length+1)^2 :=
  cost_pow _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@(let za := (@_root_.Polynomial.{0} Nat (@_root_.Nat.instSemiring)); let zb := (@_root_.HAdd.hAdd.{0, 0, 0} (@za) (@za) (@za) (@_root_.instHAdd.{0} (@za) (@_root_.Polynomial.instAdd.{0} Nat (@_root_.Nat.instSemiring))));
            let zc := (@_root_.List.{0} (@«α»)); let zd := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zc)); let ze := (@_root_.Prod.{0, 0} (@zc)); let zf := (@ze (@zc)); let zg := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.listCode (@«α») (@«ea»));
            let zh := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.prodCode (@zc)); let zi := (@zh (@zc) (@zg) (@zg)); let zj := (@zd (@zf) (@zg) (@zi)); let zk := (@_root_.Prod.mk.{0, 0} (@zc)); let zl := (@zk (@zc)); let zm := (@_root_.id.{1} (@zc)); let zn := (@_root_.List.nil.{0} (@«α»));
            let zo := (@(fun (_pt_v2 : (@zc)) => (@zn))); let zp := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.identity (@zc) (@zg)); let zq := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.constant (@zc) (@zc) (@zg) (@zg) (@zn));
            let zr := (@zj ((@(fun («a» : (@zc)) => (@zl (@zm (@«a»)) (@zn)))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.pair (@zc) (@zc) (@zc) (@zg) (@zg) (@zg) (@zm) ((@zo) :) (@zp) (@zq)));
            let zs := (@_root_.HMul.hMul.{0, 0, 0} (@za) (@za) (@za) (@_root_.instHMul.{0} (@za) (@_root_.Polynomial.instMul.{0} Nat (@_root_.Nat.instSemiring)))); let zt := (@_root_.Semiring.toNonAssocSemiring.{0} Nat (@_root_.Nat.instSemiring));
            let zu := (@_root_.Semiring.toNonAssocSemiring.{0} (@za) (@_root_.Polynomial.semiring.{0} Nat (@_root_.Nat.instSemiring)));
            let zv := (@_root_.DFunLike.coe.{1, 1, 1} (@_root_.RingHom.{0, 0} Nat (@za) (@zt) (@zu)) Nat ((@(fun (_pt_v3 : Nat) => (@za))) :) (@_root_.RingHom.instFunLike.{0, 0} Nat (@za) (@zt) (@zu)) (@_root_.Polynomial.C.{0} Nat (@_root_.Nat.instSemiring))); let zw := (@_root_.OfNat.ofNat.{0} Nat);
            let zx := (@zw (nat_lit 4) (@_root_.instOfNatNat (nat_lit 4))); let zy := (@zv (@zx)); let zz := (@zs (@zy)); let zA := (@_root_.Polynomial.X.{0} Nat (@_root_.Nat.instSemiring)); let zB := (@zb (@zA)); let zC := (@zB (@zr)); let zD := (@zz (@zC)); let zE := (@zw (nat_lit 2) (@_root_.instOfNatNat (nat_lit 2)));
            let zF := (@zv (@zE)); let zG := (@zb (@zD) (@zF)); let zH := (@_root_.Polynomial.comp.{0} Nat (@_root_.Nat.instSemiring)); let zI := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zf)); let zJ := (@zI (@zc) (@zi)); let zK := (@zJ (@zg)); let zL := (@_root_.Prod.fst.{0, 0} (@zc)); let zM := (@zL (@zc));
            let zN := (@_root_.Prod.snd.{0, 0} (@zc) (@zc));
            let zO := (@zK ((@(fun («x» : (@zf)) => (@_root_.HAppend.hAppend.{0, 0, 0} (@zc) (@zc) (@zc) (@_root_.instHAppendOfAppend.{0} (@zc) (@_root_.List.instAppend.{0} (@«α»))) (@_root_.List.reverse.{0} (@«α») (@zM (@«x»))) (@zN (@«x»))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listRevAppend (@«α») (@«ea») (@«d»)));
            let zP := (@zw (nat_lit 1) (@_root_.instOfNatNat (nat_lit 1))); let zQ := (@zj ((@(fun (_pt_v5 : (@zc)) => (@zl (@_pt_v5) (@_pt_v5)))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.duplicate (@zc) (@zg))); let zR := (@zB (@zQ)); let zS := (@zz (@zR)); let zT := (@zb (@zS) (@zF)); let zU := (@zI (@zf));
            let zV := (@zU (@zi) (@zi)); let zW := (@zV ((@(fun (_pt_v6 : (@zf)) => (@zl (@zm (@zM (@_pt_v6))) (@zo (@zN (@_pt_v6)))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.parallel (@zc) (@zc) (@zc) (@zg) (@zg) (@zg) (@zm) (@zc) (@zg) ((@zo) :) (@zp) (@zq)));
            let zX := (@zw (nat_lit 14) (@_root_.instOfNatNat (nat_lit 14))); let zY := (@zv (@zX)); let zZ := (@zs (@zY) (@zA)); let zba := (@StackProcedure.DegreeCertificate.add (@zZ)); let zbb := (@zw (nat_lit 8) (@_root_.instOfNatNat (nat_lit 8))); let zbc := (@zv (@zbb)); let zbd := (@zw (nat_lit 0) (@_root_.instOfNatNat (nat_lit 0)));
            let zbe := (@StackProcedure.DegreeCertificate.mul (@zY) (@zA) (@zbd) (@zP) (@StackProcedure.DegreeCertificate.c (@zX)) (@StackProcedure.DegreeCertificate.x)); let zbf := (@StackProcedure.DegreeCertificate.c (@zbb)); let zbg := (@zba (@zbc) (@zP) (@zbd) (@zbe) (@zbf)); let zbh := (@StackProcedure.DegreeCertificate.mul (@zy));
            let zbi := (@StackProcedure.DegreeCertificate.c (@zx)); let zbj := (@StackProcedure.DegreeCertificate.add (@zA)); let zbk := (@zbj (@zQ) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zbg)); let zbl := (@StackProcedure.DegreeCertificate.c (@zE)); let zbm := (@_root_.Function.comp.{1, 1, 1} (@zf));
            let zbn := (@zbm (@zf) (@zf)); let zbo := (@(fun (_pt_v7 : (@zf)) => (@zl (@zo (@zM (@_pt_v7))) (@zN (@_pt_v7))))); let zbp := (@_root_.Prod.swap.{0, 0} (@zc)); let zbq := (@zbp (@zc)); let zbr := (@(fun (_pt_v8 : (@zf)) => (@zl (@zm (@zM (@_pt_v8))) (@zN (@_pt_v8))))); let zbs := (@zbn (@zbq) ((@zbr) :));
            let zbt := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.comp (@zf)); let zbu := (@zbt (@zf) (@zf)); let zbv := (@zbu (@zi) (@zi) (@zi)); let zbw := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.left (@zc) (@zc) (@zc) (@zg) (@zg)); let zbx := (@zbw ((@zo) :) (@zq) (@zg));
            let zby := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.swap (@zc)); let zbz := (@zby (@zc) (@zg) (@zg)); let zbA := (@zbw (@zm) (@zp) (@zg)); let zbB := (@zbv ((@zbr) :) (@zbq) (@zbz) (@zbA)); let zbC := (@zV (@zbn ((@zbo) :) (@zbs)) (@zbv (@zbs) ((@zbo) :) (@zbx) (@zbB))); let zbD := (@zB (@zbC));
            let zbE := (@zz (@zbD)); let zbF := (@zb (@zbE) (@zF)); let zbG := (@zV (@zbq) (@zbz)); let zbH := (@zH (@zbG)); let zbI := (@zV (@zbs) (@zbB)); let zbJ := (@zB (@zbI)); let zbK := (@zz (@zbJ)); let zbL := (@zb (@zbK) (@zF)); let zbM := (@zV ((@zbo) :) (@zbx)); let zbN := (@zV ((@zbr) :) (@zbA)); let zbO := (@zB (@zbN));
            let zbP := (@zz (@zbO)); let zbQ := (@zb (@zbP) (@zF)); let zbR := (@zb (@zZ)); let zbS := (@zs (@zbc)); let zbT := (@zd (@zc) (@zg) (@zg)); let zbU := (@zbT (@zm) (@zp)); let zbV := (@zbS (@zbU)); let zbW := (@zw (nat_lit 11) (@_root_.instOfNatNat (nat_lit 11))); let zbX := (@zv (@zbW));
            let zbY := (@StackProcedure.DegreeCertificate.mul (@zbc)); let zbZ := (@StackProcedure.DegreeCertificate.numeral (nat_lit 1)); let zca := (@StackProcedure.DegreeCertificate.c (@zbW));
            let zcb := (@StackProcedure.DegreeCertificate.add (@zbR (@zbV)) (@zbX) (@zP) (@zbd) (@zba (@zbV) (@zP) (@zbd) (@zbe) (@zbY (@zbU) (@zbd) (@zbd) (@zbf) (@zbZ))) (@zca)); let zcc := (@zbj (@zbN) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zcb)); let zcd := (@StackProcedure.DegreeCertificate.comp (@zbG));
            let zce := (@zw (nat_lit 7) (@_root_.instOfNatNat (nat_lit 7))); let zcf := (@zv (@zce)); let zcg := (@StackProcedure.DegreeCertificate.add (@zs (@zcf) (@zA))); let zch := (@StackProcedure.DegreeCertificate.c (@zce));
            let zci := (@StackProcedure.DegreeCertificate.mul (@zcf) (@zA) (@zbd) (@zP) (@zch) (@StackProcedure.DegreeCertificate.x)); let zcj := (@zcg (@zbX) (@zP) (@zbd) (@zci) (@zca));
            let zck := (@StackProcedure.DegreeCertificate.add (@zb (@zbN) (@zbQ)) (@zbH (@zbO)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zbN) (@zbQ) (@zP) (@zP) (@zcb) (@StackProcedure.DegreeCertificate.add (@zbP) (@zF) (@zP) (@zbd) (@zbh (@zbO) (@zbd) (@zP) (@zbi) (@zcc)) (@zbl))) (@zcd (@zbO) (@zP) (@zP) (@zcj) (@zcc)));
            let zcl := (@zbj (@zbI) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zck)); let zcm := (@zbT ((@zo) :) (@zq)); let zcn := (@zbS (@zcm)); let zco := (@zs (@zF) (@zA)); let zcp := (@StackProcedure.DegreeCertificate.add (@zco));
            let zcq := (@_root_.HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@_root_.instHAdd.{0} Nat (@_root_.instAddNat))); let zcr := (@_root_.List.length.{0} Bool); let zcs := (@zcq (@zcr (@zg (@zn))) (@zE)); let zct := (@StackProcedure.DegreeCertificate.mul (@zF) (@zA) (@zbd) (@zP) (@zbl) (@StackProcedure.DegreeCertificate.x));
            let zcu := (@zcp (@zv (@zcs)) (@zP) (@zbd) (@zct) (@StackProcedure.DegreeCertificate.c (@zcs)));
            let zcv := (@StackProcedure.DegreeCertificate.add (@zb (@zbI) (@zbL)) (@zH (@zbM) (@zbJ)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zbI) (@zbL) (@zP) (@zP) (@zck) (@StackProcedure.DegreeCertificate.add (@zbK) (@zF) (@zP) (@zbd) (@zbh (@zbJ) (@zbd) (@zP) (@zbi) (@zcl)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zbM) (@zbJ) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zbR (@zcn)) (@zbX) (@zP) (@zbd) (@zba (@zcn) (@zP) (@zP) (@zbe) (@zbY (@zcm) (@zbd) (@zP) (@zbf) (@zcu))) (@zca)) (@zcl)));
            let zcw := (@zbj (@zbC) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zcv));
            let zcx := (@StackProcedure.DegreeCertificate.add (@zb (@zQ) (@zT)) (@zH (@zW) (@zR)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zQ) (@zT) (@zP) (@zP) (@zbg) (@StackProcedure.DegreeCertificate.add (@zS) (@zF) (@zP) (@zbd) (@zbh (@zR) (@zbd) (@zP) (@zbi) (@zbk)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zW) (@zR) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zb (@zbC) (@zbF)) (@zbH (@zbD)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zbC) (@zbF) (@zP) (@zP) (@zcv) (@StackProcedure.DegreeCertificate.add (@zbE) (@zF) (@zP) (@zbd) (@zbh (@zbD) (@zbd) (@zP) (@zbi) (@zcw)) (@zbl))) (@zcd (@zbD) (@zP) (@zP) (@zcj) (@zcw))) (@zbk)));
            let zcy := (@zbj (@zr) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zcx)); let zcz := (@_root_.Prod.{0, 0} Nat (@zf)); let zcA := (@_root_.Prod.{0, 0} (@«α»)); let zcB := (@zcA (@zc)); let zcC := (@_root_.Prod.fst.{0, 0} (@«α») (@zc)); let zcD := (@_root_.Prod.snd.{0, 0} (@«α») (@zc));
            let zcE := (@(fun (_pt_v10 : (@zcB)) => (@_root_.List.cons.{0} (@«α») (@zcC (@_pt_v10)) (@zcD (@_pt_v10))))); let zcF := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.listScan (@«α») (@zc) ((@zcE) :));
            let zcG := (@(fun (_pt_v9 : (@zcz)) => (@_root_.Nat.iterate.{1} (@zf) (@zcF) (@_root_.Prod.fst.{0, 0} Nat (@zf) (@_pt_v9)) (@_root_.Prod.snd.{0, 0} Nat (@zf) (@_pt_v9))))); let zcH := (@_root_.Prod.mk.{0, 0} Nat (@zf)); let zcI := (@zbm (@zc)); let zcJ := (@(fun (_pt_v12 : (@zc)) => (@zcr (@zg (@_pt_v12)))));
            let zcK := (@zcI Nat ((@zcJ) :) (@zM)); let zcL := (@_root_.id.{1} (@zf)); let zcM := (@(fun (_pt_v11 : (@zf)) => (@zcH (@zcK (@_pt_v11)) (@zcL (@_pt_v11))))); let zcN := (@(fun («n» : Nat) => (@_root_.List.replicate.{0} Bool (@«n») (@_root_.Bool.true))));
            let zcO := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.prodCode Nat (@zf) ((@zcN) :) (@zi)); let zcP := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listCons (@«α») (@«ea»));
            let zcQ := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listScanP (@«α») (@zc) (@«ea») (@zg) ((@zcE) :) (@«d») (@zcP)); let zcR := (@_root_.OfNat.ofNat.{0} (@za) (nat_lit 1) (@_root_.One.toOfNat1.{0} (@za) (@_root_.Polynomial.instOne.{0} Nat (@_root_.Nat.instSemiring)))); let zcS := (@zb (@zco) (@zcR));
            let zcT := (@zb (@zcS) (@zA));
            let zcU := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.iterate (@zf) (@zi) (@zcF) (@zcQ) (@zcT) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.foldList._proof_3 (@«α») (@zc) (@«ea») (@zg) ((@zcE) :) (@zA) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listRevAppend._proof_2 (@«α») (@«ea»))));
            let zcV := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.pair (@zf)); let zcW := (@zbt (@zc)); let zcX := (@_root_.List.{0} Bool); let zcY := (@_root_.id.{1} (@zcX)); let zcZ := (@(fun (_pt_v14 : (@zc)) => (@zcY (@zg (@_pt_v14)))));
            let zda := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.precompose (@zcX) Nat (@zc) (@zcY) ((@zcN) :) (@zcr) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.length) (@zg)); let zdb := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.first (@zc)); let zdc := (@zdb (@zc) (@zg) (@zg));
            let zdd := (@zcW Nat (@zi) ((@zcZ) :) ((@zcN) :) (@zM) ((@zcJ) :) (@zda) (@zdc)); let zde := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.identity (@zf) (@zi)); let zdf := (@zcV Nat (@zf) (@zi) ((@zcN) :) (@zi) (@zcK) (@zcL) (@zdd) (@zde));
            let zdg := (@zV (@zbm (@zcz) (@zf) ((@zcG) :) ((@zcM) :)) (@zbt (@zcz) (@zf) (@zi) (@zcO) (@zi) ((@zcM) :) ((@zcG) :) (@zcU) (@zdf))); let zdh := (@zB (@zdg)); let zdi := (@zz (@zdh)); let zdj := (@zb (@zdi) (@zF)); let zdk := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.second (@zc) (@zc) (@zg) (@zg));
            let zdl := (@zK (@zN) (@zdk)); let zdm := (@zI (@zcz) (@zi) (@zcO) ((@zcM) :) (@zdf)); let zdn := (@zB (@zdm)); let zdo := (@zz (@zdn)); let zdp := (@zb (@zdo) (@zF)); let zdq := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zcz)); let zdr := (@zdq (@zf) (@zcO) (@zi) ((@zcG) :) (@zcU));
            let zds := (@_root_.Prod.{0, 0} (@zf)); let zdt := (@zds (@zf)); let zdu := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.prodCode (@zf)); let zdv := (@zdu (@zf) (@zi) (@zi)); let zdw := (@_root_.Prod.mk.{0, 0} (@zf));
            let zdx := (@zI (@zdt) (@zi) (@zdv) ((@(fun (_pt_v15 : (@zf)) => (@zdw (@zf) (@_pt_v15) (@_pt_v15)))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.duplicate (@zf) (@zi))); let zdy := (@zB (@zdx)); let zdz := (@zz (@zdy)); let zdA := (@zb (@zdz) (@zF));
            let zdB := (@StackProcedure.DegreeCertificate.add (@zb (@zdx) (@zdA))); let zdC := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zdt)); let zdD := (@zdC (@zcz) (@zdv) (@zcO)); let zdE := (@_root_.Prod.fst.{0, 0} (@zf)); let zdF := (@zdE (@zf)); let zdG := (@_root_.Prod.snd.{0, 0} (@zf));
            let zdH := (@zdG (@zf)); let zdI := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.parallel (@zf)); let zdJ := (@zdD ((@(fun (_pt_v16 : (@zdt)) => (@zcH (@zcK (@zdF (@_pt_v16))) (@zcL (@zdH (@_pt_v16)))))) :) (@zdI Nat (@zf) (@zi) ((@zcN) :) (@zi) (@zcK) (@zf) (@zi) (@zcL) (@zdd) (@zde)));
            let zdK := (@zbj (@zdx) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zbg)); let zdL := (@StackProcedure.DegreeCertificate.add (@zdx) (@zdA) (@zP) (@zP) (@zbg) (@StackProcedure.DegreeCertificate.add (@zdz) (@zF) (@zP) (@zbd) (@zbh (@zdy) (@zbd) (@zP) (@zbi) (@zdK)) (@zbl))); let zdM := (@zds Nat);
            let zdN := (@zdu Nat (@zi) ((@zcN) :)); let zdO := (@zdC (@zdM) (@zdv) (@zdN)); let zdP := (@_root_.Function.comp.{1, 1, 1} (@zdt)); let zdQ := (@(fun (_pt_v17 : (@zdM)) => (@zdw Nat (@zcL (@zdE Nat (@_pt_v17))) (@zdG Nat (@_pt_v17))))); let zdR := (@_root_.Prod.swap.{0, 0} Nat (@zf));
            let zdS := (@(fun (_pt_v18 : (@zdt)) => (@zcH (@zcK (@zdF (@_pt_v18))) (@zdH (@_pt_v18))))); let zdT := (@zdP (@zcz) (@zdM) (@zdR) ((@zdS) :)); let zdU := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.comp (@zdt)); let zdV := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.left (@zf));
            let zdW := (@zdV (@zf)); let zdX := (@zdW Nat (@zi) (@zi) (@zcL) (@zde) ((@zcN) :)); let zdY := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.swap Nat (@zf) ((@zcN) :) (@zi)); let zdZ := (@zdV Nat (@zf) (@zi) ((@zcN) :) (@zcK) (@zdd) (@zi));
            let zea := (@zdU (@zcz) (@zdM) (@zdv) (@zcO) (@zdN) ((@zdS) :) (@zdR) (@zdY) (@zdZ)); let zeb := (@zdO (@zdP (@zdM) (@zdM) ((@zdQ) :) (@zdT)) (@zdU (@zdM) (@zdM) (@zdv) (@zdN) (@zdN) (@zdT) ((@zdQ) :) (@zdX) (@zea))); let zec := (@zB (@zeb)); let zed := (@zz (@zec)); let zee := (@zb (@zed) (@zF));
            let zef := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zdM)); let zeg := (@_root_.Prod.swap.{0, 0} (@zf)); let zeh := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.swap (@zf)); let zei := (@zef (@zcz) (@zdN) (@zcO) (@zeg Nat) (@zeh Nat (@zi) ((@zcN) :))); let zej := (@zdO (@zdT) (@zea));
            let zek := (@zB (@zej)); let zel := (@zz (@zek)); let zem := (@zb (@zel) (@zF)); let zen := (@zef (@zdM) (@zdN) (@zdN) ((@zdQ) :) (@zdX)); let zeo := (@zdD ((@zdS) :) (@zdZ)); let zep := (@zB (@zeo)); let zeq := (@zz (@zep)); let zer := (@zb (@zeq) (@zF)); let zes := (@zdq (@zdM) (@zcO) (@zdN) (@zdR) (@zdY));
            let zet := (@zI Nat (@zi) ((@zcN) :) (@zcK) (@zdd)); let zeu := (@zbS (@zet)); let zev := (@zJ ((@zcZ) :) (@zM) (@zdc)); let zew := (@zB (@zev)); let zex := (@zz (@zew)); let zey := (@zb (@zex) (@zF)); let zez := (@zd Nat ((@zcZ) :) ((@zcN) :) ((@zcJ) :) (@zda)); let zeA := (@zcg (@zcf) (@zP) (@zbd) (@zci) (@zch));
            let zeB := (@zbj (@zev) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zeA)); let zeC := (@zcp (@zcR) (@zP) (@zbd) (@zct) (@zbZ));
            let zeD := (@StackProcedure.DegreeCertificate.add (@zbR (@zeu)) (@zbX) (@zP) (@zbd) (@zba (@zeu) (@zP) (@zP) (@zbe) (@zbY (@zet) (@zbd) (@zP) (@zbf) (@StackProcedure.DegreeCertificate.add (@zb (@zev) (@zey)) (@zH (@zez) (@zew)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zev) (@zey) (@zP) (@zP) (@zeA) (@StackProcedure.DegreeCertificate.add (@zex) (@zF) (@zP) (@zbd) (@zbh (@zew) (@zbd) (@zP) (@zbi) (@zeB)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zez) (@zew) (@zP) (@zP) (@zeC) (@zeB))))) (@zca));
            let zeE := (@zbj (@zeo) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zeD));
            let zeF := (@StackProcedure.DegreeCertificate.add (@zb (@zeo) (@zer)) (@zH (@zes) (@zep)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zeo) (@zer) (@zP) (@zP) (@zeD) (@StackProcedure.DegreeCertificate.add (@zeq) (@zF) (@zP) (@zbd) (@zbh (@zep) (@zbd) (@zP) (@zbi) (@zeE)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zes) (@zep) (@zP) (@zP) (@zcj) (@zeE)));
            let zeG := (@zbj (@zej) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zeF)); let zeH := (@zV (@zcL) (@zde)); let zeI := (@zbS (@zeH)); let zeJ := (@StackProcedure.DegreeCertificate.add (@zbR (@zeI)) (@zbX) (@zP) (@zbd) (@zba (@zeI) (@zP) (@zbd) (@zbe) (@zbY (@zeH) (@zbd) (@zbd) (@zbf) (@zbZ))) (@zca));
            let zeK := (@StackProcedure.DegreeCertificate.add (@zb (@zej) (@zem)) (@zH (@zen) (@zek)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zej) (@zem) (@zP) (@zP) (@zeF) (@StackProcedure.DegreeCertificate.add (@zel) (@zF) (@zP) (@zbd) (@zbh (@zek) (@zbd) (@zP) (@zbi) (@zeG)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zen) (@zek) (@zP) (@zP) (@zeJ) (@zeG)));
            let zeL := (@zbj (@zeb) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zeK));
            let zeM := (@zdB (@zH (@zdJ) (@zdy)) (@zP) (@zP) (@zdL) (@StackProcedure.DegreeCertificate.comp (@zdJ) (@zdy) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zb (@zeb) (@zee)) (@zH (@zei) (@zec)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zeb) (@zee) (@zP) (@zP) (@zeK) (@StackProcedure.DegreeCertificate.add (@zed) (@zF) (@zP) (@zbd) (@zbh (@zec) (@zbd) (@zP) (@zbi) (@zeL)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zei) (@zec) (@zP) (@zP) (@zcj) (@zeL))) (@zdK)));
            let zeN := (@zbj (@zdm) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zeM)); let zeO := (@zs (@zbX) (@zA)); let zeP := (@zV (@zcF)); let zeQ := (@zeP (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.inplace (@zf) (@zi) (@zcF) (@zcQ))); let zeR := (@zH (@zeQ) (@zcT)); let zeS := (@zb (@zeR) (@zcR));
            let zeT := (@zs (@zA) (@zeS)); let zeU := (@zw (nat_lit 9) (@_root_.instOfNatNat (nat_lit 9))); let zeV := (@zbS (@zA)); let zeW := (@zb (@zeV)); let zeX := (@zw (nat_lit 5) (@_root_.instOfNatNat (nat_lit 5))); let zeY := (@zv (@zeX)); let zeZ := (@zs (@zeY)); let zfa := (@zeP (@zcQ)); let zfb := (@zeZ (@zfa));
            let zfc := (@StackProcedure.DegreeCertificate.add (@zeV)); let zfd := (@zbY (@zA) (@zbd) (@zP) (@zbf) (@StackProcedure.DegreeCertificate.x)); let zfe := (@StackProcedure.DegreeCertificate.mul (@zeY)); let zff := (@StackProcedure.DegreeCertificate.c (@zeX)); let zfg := (@_root_.Prod.{0, 0} Bool (@zf));
            let zfh := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.prodCode Bool (@zf) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zi)); let zfi := (@_root_.Prod.mk.{0, 0} Bool (@zf)); let zfj := (@_root_.List.isEmpty.{0} (@«α»)); let zfk := (@zcI Bool (@zfj) (@zM));
            let zfl := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listEmpty (@«α») (@«ea»)); let zfm := (@zcW Bool (@zi) (@zg) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zM) (@zfj) (@zfl) (@zdc));
            let zfn := (@zI (@zfg) (@zi) (@zfh) ((@(fun (_pt_v19 : (@zf)) => (@zfi (@zfk (@_pt_v19)) (@zcL (@_pt_v19))))) :) (@zcV Bool (@zf) (@zi) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zi) (@zfk) (@zcL) (@zfm) (@zde))); let zfo := (@zB (@zfn)); let zfp := (@zz (@zfo)); let zfq := (@zb (@zfp) (@zF));
            let zfr := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zfg)); let zfs := (@zfr (@zf)); let zft := (@_root_.ite.{1} (@zf)); let zfu := (@_root_.Eq.{1} Bool); let zfv := (@_root_.Prod.fst.{0, 0} Bool (@zf)); let zfw := (@_root_.Prod.snd.{0, 0} Bool (@zf)); let zfx := (@_root_.List.tail.{0} (@«α»));
            let zfy := (@zcI (@zc) (@zfx) (@zM)); let zfz := (@_root_.Prod.mk.{0, 0} (@«α»)); let zfA := (@zfz (@zc)); let zfB := (@(fun («xs» : (@zc)) => (@_root_.List.headD.{0} (@«α») (@«xs») (@«d»)))); let zfC := (@zcI (@«α») ((@zfB) :) (@zM)); let zfD := (@(fun (_pt_v21 : (@zf)) => (@zfA (@zfC (@_pt_v21)) (@zN (@_pt_v21)))));
            let zfE := (@zbm (@zcB) (@zc) ((@zcE) :) ((@zfD) :)); let zfF := (@(fun (_pt_v23 : (@zf)) => (@zl (@zfy (@_pt_v23)) (@zfE (@_pt_v23))))); let zfG := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listTail (@«α») (@«ea»)); let zfH := (@zcW (@zc) (@zi) (@zg) (@zg) (@zM) (@zfx) (@zfG) (@zdc));
            let zfI := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.prodCode (@«α»)); let zfJ := (@zfI (@zc) (@«ea») (@zg)); let zfK := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listHead (@«α») (@«ea») (@«d»)); let zfL := (@zcW (@«α») (@zi) (@zg) (@«ea») (@zM) ((@zfB) :) (@zfK) (@zdc));
            let zfM := (@zcV (@«α») (@zc) (@zi) (@«ea») (@zg) (@zfC) (@zN) (@zfL) (@zdk)); let zfN := (@zbt (@zcB) (@zc) (@zi) (@zfJ) (@zg) ((@zfD) :) ((@zcE) :) (@zcP) (@zfM)); let zfO := (@zcV (@zc) (@zc) (@zi) (@zg) (@zg) (@zfy) (@zfE) (@zfH) (@zfN));
            let zfP := (@zfs (@zfh) (@zi) ((@(fun (_pt_v20 : (@zfg)) => (@(let zfQ := (@zfv (@_pt_v20)); let zfR := (@zfw (@_pt_v20));
            (@zft (@zfu (@zfQ) (@_root_.Bool.true)) (@_root_.instDecidableEqBool (@zfQ) (@_root_.Bool.true)) (@zcL (@zfR)) (@zl (@zfy (@zfR)) (@zfE (@zfR)))))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.choose (@zf) (@zf) (@zi) (@zi) ((@zfF) :) (@zcL) (@zfO) (@zde))); let zfS := (@zdC (@zfg) (@zdv) (@zfh));
            let zfT := (@zfS ((@(fun (_pt_v24 : (@zdt)) => (@zfi (@zfk (@zdF (@_pt_v24))) (@zcL (@zdH (@_pt_v24)))))) :) (@zdI Bool (@zf) (@zi) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zi) (@zfk) (@zf) (@zi) (@zcL) (@zfm) (@zde))); let zfU := (@zds Bool);
            let zfV := (@zdu Bool (@zi) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode)); let zfW := (@zdC (@zfU) (@zdv) (@zfV)); let zfX := (@(fun (_pt_v25 : (@zfU)) => (@zdw Bool (@zcL (@zdE Bool (@_pt_v25))) (@zdG Bool (@_pt_v25))))); let zfY := (@_root_.Prod.swap.{0, 0} Bool (@zf));
            let zfZ := (@(fun (_pt_v26 : (@zdt)) => (@zfi (@zfk (@zdF (@_pt_v26))) (@zdH (@_pt_v26))))); let zga := (@zdP (@zfg) (@zfU) (@zfY) ((@zfZ) :)); let zgb := (@zdW Bool (@zi) (@zi) (@zcL) (@zde) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode));
            let zgc := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.swap Bool (@zf) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zi)); let zgd := (@zdV Bool (@zf) (@zi) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zfk) (@zfm) (@zi));
            let zge := (@zdU (@zfg) (@zfU) (@zdv) (@zfh) (@zfV) ((@zfZ) :) (@zfY) (@zgc) (@zgd)); let zgf := (@zfW (@zdP (@zfU) (@zfU) ((@zfX) :) (@zga)) (@zdU (@zfU) (@zfU) (@zdv) (@zfV) (@zfV) (@zga) ((@zfX) :) (@zgb) (@zge))); let zgg := (@zB (@zgf)); let zgh := (@zz (@zgg)); let zgi := (@zb (@zgh) (@zF));
            let zgj := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zfU)); let zgk := (@zgj (@zfg) (@zfV) (@zfh) (@zeg Bool) (@zeh Bool (@zi) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode))); let zgl := (@zfW (@zga) (@zge)); let zgm := (@zB (@zgl)); let zgn := (@zz (@zgm));
            let zgo := (@zb (@zgn) (@zF)); let zgp := (@zgj (@zfU) (@zfV) (@zfV) ((@zfX) :) (@zgb)); let zgq := (@zfS ((@zfZ) :) (@zgd)); let zgr := (@zB (@zgq)); let zgs := (@zz (@zgr)); let zgt := (@zb (@zgs) (@zF)); let zgu := (@zfr (@zfU) (@zfh) (@zfV) (@zfY) (@zgc));
            let zgv := (@zI Bool (@zi) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zfk) (@zfm)); let zgw := (@zbS (@zgv)); let zgx := (@zK (@zM) (@zdc)); let zgy := (@zB (@zgx)); let zgz := (@zz (@zgy)); let zgA := (@zb (@zgz) (@zF)); let zgB := (@StackProcedure.DegreeCertificate.add (@zb (@zgx) (@zgA)));
            let zgC := (@zd Bool (@zg) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zfj) (@zfl)); let zgD := (@zbj (@zgx) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zeA));
            let zgE := (@StackProcedure.DegreeCertificate.add (@zgx) (@zgA) (@zP) (@zP) (@zeA) (@StackProcedure.DegreeCertificate.add (@zgz) (@zF) (@zP) (@zbd) (@zbh (@zgy) (@zbd) (@zP) (@zbi) (@zgD)) (@zbl))); let zgF := (@_root_.Sum.{0, 0} Unit (@zcB));
            let zgG := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.sumCode Unit (@zcB) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@zfJ));
            let zgH := (@zd (@zgF) (@zg) (@zgG) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.listView (@«α»)) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listUncons (@«α») (@«ea»))); let zgI := (@zB (@zgH)); let zgJ := (@zz (@zgI)); let zgK := (@zb (@zgJ) (@zF));
            let zgL := (@StackProcedure.DegreeCertificate.add (@zb (@zgH) (@zgK))); let zgM := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zgF)); let zgN := (@_root_.Sum.elim.{0, 0, 1} Unit (@zcB)); let zgO := (@(fun (_pt_v27 : Unit) => (@_root_.Bool.true)));
            let zgP := (@(fun (_pt_v28 : (@zcB)) => (@_root_.Bool.false))); let zgQ := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.casesSum Unit (@zcB)); let zgR := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.constant Unit);
            let zgS := (@zgR Bool (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@_root_.Bool.true));
            let zgT := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.constant (@zcB) Bool (@zfJ) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@_root_.Bool.false));
            let zgU := (@zgM Bool (@zgG) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zgN Bool ((@zgO) :) ((@zgP) :)) (@zgQ Bool (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@zfJ) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) ((@zgO) :) ((@zgP) :) (@zgS) (@zgT)));
            let zgV := (@zbj (@zgH) (@zP) (@zbd) (@StackProcedure.DegreeCertificate.x) (@zbZ)); let zgW := (@StackProcedure.DegreeCertificate.add (@zgH) (@zgK) (@zbd) (@zP) (@zbZ) (@StackProcedure.DegreeCertificate.add (@zgJ) (@zF) (@zP) (@zbd) (@zbh (@zgI) (@zbd) (@zP) (@zbi) (@zgV)) (@zbl)));
            let zgX := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound Unit); let zgY := (@zgX Bool (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) ((@zgO) :));
            let zgZ := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.shared Unit); let zha := (@zgY (@zgZ Bool (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) ((@zgO) :) (@zgS)));
            let zhb := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zcB)); let zhc := (@zhb Bool (@zfJ) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) ((@zgP) :)); let zhd := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.shared (@zcB));
            let zhe := (@zhc (@zhd Bool (@zfJ) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) ((@zgP) :) (@zgT))); let zhf := (@zgY (@zgS)); let zhg := (@zeZ (@zhf)); let zhh := (@zcq (@zcr (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode (@_root_.Bool.true))) (@zE)); let zhi := (@zhc (@zgT));
            let zhj := (@zeZ (@zhi)); let zhk := (@zcq (@zcr (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode (@_root_.Bool.false))) (@zE));
            let zhl := (@StackProcedure.DegreeCertificate.add (@zbR (@zgw)) (@zbX) (@zP) (@zbd) (@zba (@zgw) (@zP) (@zP) (@zbe) (@zbY (@zgv) (@zbd) (@zP) (@zbf) (@zgB (@zH (@zgC) (@zgy)) (@zP) (@zP) (@zgE) (@StackProcedure.DegreeCertificate.comp (@zgC) (@zgy) (@zP) (@zP) (@zgL (@zH (@zgU) (@zgI)) (@zP) (@zP) (@zgW) (@StackProcedure.DegreeCertificate.comp (@zgU) (@zgI) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zb (@zha) (@zhe)) (@zcR) (@zP) (@zbd) (@StackProcedure.DegreeCertificate.add (@zha) (@zhe) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zeW (@zhg)) (@zy) (@zP) (@zbd) (@zfc (@zhg) (@zP) (@zP) (@zfd) (@zfe (@zhf) (@zbd) (@zP) (@zff) (@zcp (@zv (@zhh)) (@zP) (@zbd) (@zct) (@StackProcedure.DegreeCertificate.c (@zhh))))) (@zbi)) (@StackProcedure.DegreeCertificate.add (@zeW (@zhj)) (@zy) (@zP) (@zbd) (@zfc (@zhj) (@zP) (@zP) (@zfd) (@zfe (@zhi) (@zbd) (@zP) (@zff) (@zcp (@zv (@zhk)) (@zP) (@zbd) (@zct) (@StackProcedure.DegreeCertificate.c (@zhk))))) (@zbi))) (@zbZ)) (@zgV))) (@zgD))))) (@zca));
            let zhm := (@zbj (@zgq) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zhl));
            let zhn := (@StackProcedure.DegreeCertificate.add (@zb (@zgq) (@zgt)) (@zH (@zgu) (@zgr)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zgq) (@zgt) (@zP) (@zP) (@zhl) (@StackProcedure.DegreeCertificate.add (@zgs) (@zF) (@zP) (@zbd) (@zbh (@zgr) (@zbd) (@zP) (@zbi) (@zhm)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zgu) (@zgr) (@zP) (@zP) (@zcj) (@zhm)));
            let zho := (@zbj (@zgl) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zhn));
            let zhp := (@StackProcedure.DegreeCertificate.add (@zb (@zgl) (@zgo)) (@zH (@zgp) (@zgm)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zgl) (@zgo) (@zP) (@zP) (@zhn) (@StackProcedure.DegreeCertificate.add (@zgn) (@zF) (@zP) (@zbd) (@zbh (@zgm) (@zbd) (@zP) (@zbi) (@zho)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zgp) (@zgm) (@zP) (@zP) (@zeJ) (@zho)));
            let zhq := (@zbj (@zgf) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zhp));
            let zhr := (@zdB (@zH (@zfT) (@zdy)) (@zP) (@zP) (@zdL) (@StackProcedure.DegreeCertificate.comp (@zfT) (@zdy) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zb (@zgf) (@zgi)) (@zH (@zgk) (@zgg)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zgf) (@zgi) (@zP) (@zP) (@zhp) (@StackProcedure.DegreeCertificate.add (@zgh) (@zF) (@zP) (@zbd) (@zbh (@zgg) (@zbd) (@zP) (@zbi) (@zhq)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zgk) (@zgg) (@zP) (@zP) (@zcj) (@zhq))) (@zdK)));
            let zhs := (@zbj (@zfn) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zhr)); let zht := (@_root_.List.cons.{0} Bool); let zhu := (@zht (@_root_.Bool.true)); let zhv := (@zht (@_root_.Bool.false)); let zhw := (@(fun (_pt_v30 : (@zfg)) => (@zht (@zfv (@_pt_v30)) (@zhv (@zi (@zfw (@_pt_v30)))))));
            let zhx := (@zfr (@zfg) ((@(fun (_pt_v29 : (@zfg)) => (@zhu (@zht (@zfv (@_pt_v29)) (@zhv (@zi (@zfw (@_pt_v29)))))))) :) ((@zhw) :) (@_root_.id.{1} (@zfg)) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.unprefix (@zfg) ((@zhw) :) (@_root_.Bool.true))); let zhy := (@zB (@zhx)); let zhz := (@zz (@zhy));
            let zhA := (@zb (@zhz) (@zF)); let zhB := (@zbn (@zcL) (@zcL)); let zhC := (@zbn ((@zfF) :) (@zcL)); let zhD := (@(fun (_pt_v32 : (@zf)) => (@zhv (@zi (@_pt_v32))))); let zhE := (@zbu ((@zhD) :) (@zi) (@zi) (@zcL));
            let zhF := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.unprefix (@zf) (@zi) (@_root_.Bool.false)); let zhG := (@zhE ((@zfF) :) (@zfO) (@zhF)); let zhH := (@zhE (@zcL) (@zde) (@zhF)); let zhI := (@zfs ((@zhw) :) (@zi) ((@(fun (_pt_v31 : (@zfg)) => (@(let zhJ := (@zfv (@_pt_v31)); let zhK := (@zfw (@_pt_v31));
            (@zft (@zfu (@zhJ) (@_root_.Bool.true)) (@_root_.instDecidableEqBool (@zhJ) (@_root_.Bool.true)) (@zhB (@zhK)) (@zhC (@zhK))))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.chooseBit (@zf) (@zf) ((@zhD) :) (@zi) (@zhC) (@zhB) (@zhG) (@zhH)));
            let zhL := (@zbj (@zhx) (@zP) (@zbd) (@StackProcedure.DegreeCertificate.x) (@zbl)); let zhM := (@zU ((@zhD) :) (@zi)); let zhN := (@zhM (@zhC)); let zhO := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.shared (@zf) (@zf) ((@zhD) :) (@zi)); let zhP := (@zhN (@zhO (@zhC) (@zhG))); let zhQ := (@zhM (@zhB));
            let zhR := (@zhQ (@zhO (@zhB) (@zhH))); let zhS := (@zhN (@zhG)); let zhT := (@zeZ (@zhS)); let zhU := (@zhM (@zcL) (@zhF)); let zhV := (@zB (@zhU)); let zhW := (@zz (@zhV)); let zhX := (@zb (@zhW) (@zF)); let zhY := (@StackProcedure.DegreeCertificate.add (@zb (@zhU) (@zhX))); let zhZ := (@zV ((@zfF) :) (@zfO));
            let zia := (@zbj (@zhU) (@zP) (@zbd) (@StackProcedure.DegreeCertificate.x) (@zbl)); let zib := (@StackProcedure.DegreeCertificate.add (@zhU) (@zhX) (@zbd) (@zP) (@zbl) (@StackProcedure.DegreeCertificate.add (@zhW) (@zF) (@zP) (@zbd) (@zbh (@zhV) (@zbd) (@zP) (@zbi) (@zia)) (@zbl))); let zic := (@zdC (@zf) (@zdv) (@zi));
            let zid := (@zic ((@(fun (_pt_v33 : (@zdt)) => (@zl (@zfy (@zdF (@_pt_v33))) (@zfE (@zdH (@_pt_v33)))))) :) (@zdI (@zc) (@zf) (@zi) (@zg) (@zi) (@zfy) (@zc) (@zg) (@zfE) (@zfH) (@zfN))); let zie := (@zds (@zc)); let zif := (@(fun (_pt_v34 : (@zie)) => (@zl (@zfE (@zdE (@zc) (@_pt_v34))) (@zdG (@zc) (@_pt_v34)))));
            let zig := (@ze (@zf)); let zih := (@zbp (@zf)); let zii := (@(fun (_pt_v35 : (@zdt)) => (@zk (@zf) (@zfy (@zdF (@_pt_v35))) (@zdH (@_pt_v35))))); let zij := (@zdP (@zig) (@zie) (@zih) ((@zii) :)); let zik := (@zdu (@zc) (@zi) (@zg)); let zil := (@zdV (@zc)); let zim := (@zil (@zc) (@zi) (@zg) (@zfE) (@zfN) (@zg));
            let zin := (@zh (@zf) (@zg) (@zi)); let zio := (@zby (@zf) (@zg) (@zi)); let zip := (@zil (@zf) (@zi) (@zg) (@zfy) (@zfH) (@zi)); let ziq := (@zdU (@zig) (@zie) (@zdv) (@zin) (@zik) ((@zii) :) (@zih) (@zio) (@zip));
            let zir := (@zic (@zdP (@zie) (@zf) ((@zif) :) (@zij)) (@zdU (@zie) (@zf) (@zdv) (@zik) (@zi) (@zij) ((@zif) :) (@zim) (@ziq))); let zis := (@zB (@zir)); let zit := (@zz (@zis)); let ziu := (@zb (@zit) (@zF)); let ziv := (@zdC (@zie) (@zdv) (@zik) (@zij) (@ziq)); let ziw := (@zB (@ziv)); let zix := (@zz (@ziw));
            let ziy := (@zb (@zix) (@zF)); let ziz := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zie) (@zf) (@zik) (@zi) ((@zif) :) (@zim)); let ziA := (@zdC (@zig) (@zdv) (@zin) ((@zii) :) (@zip)); let ziB := (@zB (@ziA)); let ziC := (@zz (@ziB)); let ziD := (@zb (@ziC) (@zF));
            let ziE := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zig) (@zie) (@zin) (@zik) (@zih) (@zio)); let ziF := (@zK (@zfy) (@zfH)); let ziG := (@zbS (@ziF)); let ziH := (@zbT (@zfx) (@zfG)); let ziI := (@(fun (_pt_v36 : Unit) => (@zn)));
            let ziJ := (@zgR (@zc) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@zg) (@zn)); let ziK := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.second (@«α») (@zc) (@«ea») (@zg));
            let ziL := (@zgM (@zc) (@zgG) (@zg) (@zgN (@zc) ((@ziI) :) (@zcD)) (@zgQ (@zc) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@zfJ) (@zg) ((@ziI) :) (@zcD) (@ziJ) (@ziK))); let ziM := (@zgX (@zc) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@zg) ((@ziI) :));
            let ziN := (@ziM (@zgZ (@zc) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@zg) ((@ziI) :) (@ziJ))); let ziO := (@zhb (@zc) (@zfJ) (@zg)); let ziP := (@ziO (@zcD)); let ziQ := (@ziP (@zhd (@zc) (@zfJ) (@zg) (@zcD) (@ziK))); let ziR := (@ziM (@ziJ)); let ziS := (@zeZ (@ziR)); let ziT := (@ziP (@ziK));
            let ziU := (@zeZ (@ziT)); let ziV := (@ze (@«α»)); let ziW := (@zh (@«α») (@zg) (@«ea»)); let ziX := (@_root_.Prod.swap.{0, 0} (@«α»)); let ziY := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.swap (@«α»)); let ziZ := (@zhb (@ziV) (@zfJ) (@ziW) (@ziX (@zc)) (@ziY (@zc) (@«ea») (@zg))); let zja := (@zB (@ziZ));
            let zjb := (@zz (@zja)); let zjc := (@zb (@zjb) (@zF)); let zjd := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@ziV)); let zje := (@zjd (@zc) (@ziW) (@zg) (@zL (@«α»)) (@zdb (@«α») (@zg) (@«ea»))); let zjf := (@zbj (@ziZ) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zcj));
            let zjg := (@StackProcedure.DegreeCertificate.add (@zbR (@ziG)) (@zbX) (@zP) (@zbd) (@zba (@ziG) (@zP) (@zP) (@zbe) (@zbY (@ziF) (@zbd) (@zP) (@zbf) (@zgB (@zH (@ziH) (@zgy)) (@zP) (@zP) (@zgE) (@StackProcedure.DegreeCertificate.comp (@ziH) (@zgy) (@zP) (@zP) (@zgL (@zH (@ziL) (@zgI)) (@zP) (@zP) (@zgW) (@StackProcedure.DegreeCertificate.comp (@ziL) (@zgI) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zb (@ziN) (@ziQ)) (@zcR) (@zP) (@zbd) (@StackProcedure.DegreeCertificate.add (@ziN) (@ziQ) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zeW (@ziS)) (@zy) (@zP) (@zbd) (@zfc (@ziS) (@zP) (@zP) (@zfd) (@zfe (@ziR) (@zbd) (@zP) (@zff) (@zcu))) (@zbi)) (@StackProcedure.DegreeCertificate.add (@zeW (@ziU)) (@zy) (@zP) (@zbd) (@zfc (@ziU) (@zP) (@zP) (@zfd) (@zfe (@ziT) (@zbd) (@zP) (@zff) (@StackProcedure.DegreeCertificate.add (@zb (@ziZ) (@zjc)) (@zH (@zje) (@zja)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@ziZ) (@zjc) (@zP) (@zP) (@zcj) (@StackProcedure.DegreeCertificate.add (@zjb) (@zF) (@zP) (@zbd) (@zbh (@zja) (@zbd) (@zP) (@zbi) (@zjf)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zje) (@zja) (@zP) (@zP) (@zeA) (@zjf))))) (@zbi))) (@zbZ)) (@zgV))) (@zgD))))) (@zca));
            let zjh := (@zbj (@ziA) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zjg));
            let zji := (@StackProcedure.DegreeCertificate.add (@zb (@ziA) (@ziD)) (@zH (@ziE) (@ziB)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@ziA) (@ziD) (@zP) (@zP) (@zjg) (@StackProcedure.DegreeCertificate.add (@ziC) (@zF) (@zP) (@zbd) (@zbh (@ziB) (@zbd) (@zP) (@zbi) (@zjh)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@ziE) (@ziB) (@zP) (@zP) (@zcj) (@zjh)));
            let zjj := (@zbj (@ziv) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zji)); let zjk := (@zK (@zfE) (@zfN)); let zjl := (@zbS (@zjk)); let zjm := (@zI (@zcB) (@zi) (@zfJ) ((@zfD) :) (@zfM)); let zjn := (@zB (@zjm)); let zjo := (@zz (@zjn)); let zjp := (@zb (@zjo) (@zF)); let zjq := (@ziO ((@zcE) :) (@zcP));
            let zjr := (@zdC (@zcB) (@zdv) (@zfJ) ((@(fun (_pt_v37 : (@zdt)) => (@zfA (@zfC (@zdF (@_pt_v37))) (@zN (@zdH (@_pt_v37)))))) :) (@zdI (@«α») (@zf) (@zi) (@«ea») (@zi) (@zfC) (@zc) (@zg) (@zN) (@zfL) (@zdk))); let zjs := (@zds (@«α»));
            let zjt := (@(fun (_pt_v38 : (@zjs)) => (@zk (@«α») (@zN (@zdE (@«α») (@_pt_v38))) (@zdG (@«α») (@_pt_v38))))); let zju := (@zcA (@zf)); let zjv := (@ziX (@zf)); let zjw := (@(fun (_pt_v39 : (@zdt)) => (@zfz (@zf) (@zfC (@zdF (@_pt_v39))) (@zdH (@_pt_v39))))); let zjx := (@zdP (@zju) (@zjs) (@zjv) ((@zjw) :));
            let zjy := (@zdu (@«α») (@zi) (@«ea»)); let zjz := (@zil (@«α») (@zi) (@zg) (@zN) (@zdk) (@«ea»)); let zjA := (@zfI (@zf) (@«ea») (@zi)); let zjB := (@ziY (@zf) (@«ea») (@zi)); let zjC := (@zdV (@«α») (@zf) (@zi) (@«ea») (@zfC) (@zfL) (@zi)); let zjD := (@zdU (@zju) (@zjs) (@zdv) (@zjA) (@zjy) ((@zjw) :) (@zjv) (@zjB) (@zjC));
            let zjE := (@zdC (@ziV) (@zdv) (@ziW) (@zdP (@zjs) (@ziV) ((@zjt) :) (@zjx)) (@zdU (@zjs) (@ziV) (@zdv) (@zjy) (@ziW) (@zjx) ((@zjt) :) (@zjz) (@zjD))); let zjF := (@zB (@zjE)); let zjG := (@zz (@zjF)); let zjH := (@zb (@zjG) (@zF)); let zjI := (@zjd (@zcB) (@ziW) (@zfJ) (@zbp (@«α»)) (@zby (@«α») (@zg) (@«ea»)));
            let zjJ := (@zdC (@zjs) (@zdv) (@zjy) (@zjx) (@zjD)); let zjK := (@zB (@zjJ)); let zjL := (@zz (@zjK)); let zjM := (@zb (@zjL) (@zF)); let zjN := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zjs) (@ziV) (@zjy) (@ziW) ((@zjt) :) (@zjz)); let zjO := (@zdC (@zju) (@zdv) (@zjA) ((@zjw) :) (@zjC));
            let zjP := (@zB (@zjO)); let zjQ := (@zz (@zjP)); let zjR := (@zb (@zjQ) (@zF)); let zjS := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zju) (@zjs) (@zjA) (@zjy) (@zjv) (@zjB)); let zjT := (@zI (@«α») (@zi) (@«ea») (@zfC) (@zfL)); let zjU := (@zbS (@zjT));
            let zjV := (@zd (@«α») (@zg) (@«ea») ((@zfB) :) (@zfK)); let zjW := (@(fun (_pt_v40 : Unit) => (@«d»))); let zjX := (@zgR (@«α») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@«ea») (@«d»)); let zjY := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.first (@«α») (@zc) (@«ea») (@zg));
            let zjZ := (@zgM (@«α») (@zgG) (@«ea») (@zgN (@«α») ((@zjW) :) (@zcC)) (@zgQ (@«α») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@zfJ) (@«ea») ((@zjW) :) (@zcC) (@zjX) (@zjY))); let zka := (@zgX (@«α») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@«ea») ((@zjW) :));
            let zkb := (@zka (@zgZ (@«α») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@«ea») ((@zjW) :) (@zjX))); let zkc := (@zhb (@«α») (@zfJ) (@«ea») (@zcC)); let zkd := (@zkc (@zhd (@«α») (@zfJ) (@«ea») (@zcC) (@zjY))); let zke := (@zka (@zjX)); let zkf := (@zeZ (@zke)); let zkg := (@zcq (@zcr (@«ea» (@«d»))) (@zE));
            let zkh := (@zkc (@zjY)); let zki := (@zeZ (@zkh));
            let zkj := (@StackProcedure.DegreeCertificate.add (@zbR (@zjU)) (@zbX) (@zP) (@zbd) (@zba (@zjU) (@zP) (@zP) (@zbe) (@zbY (@zjT) (@zbd) (@zP) (@zbf) (@zgB (@zH (@zjV) (@zgy)) (@zP) (@zP) (@zgE) (@StackProcedure.DegreeCertificate.comp (@zjV) (@zgy) (@zP) (@zP) (@zgL (@zH (@zjZ) (@zgI)) (@zP) (@zP) (@zgW) (@StackProcedure.DegreeCertificate.comp (@zjZ) (@zgI) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zb (@zkb) (@zkd)) (@zcR) (@zP) (@zbd) (@StackProcedure.DegreeCertificate.add (@zkb) (@zkd) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zeW (@zkf)) (@zy) (@zP) (@zbd) (@zfc (@zkf) (@zP) (@zP) (@zfd) (@zfe (@zke) (@zbd) (@zP) (@zff) (@zcp (@zv (@zkg)) (@zP) (@zbd) (@zct) (@StackProcedure.DegreeCertificate.c (@zkg))))) (@zbi)) (@StackProcedure.DegreeCertificate.add (@zeW (@zki)) (@zy) (@zP) (@zbd) (@zfc (@zki) (@zP) (@zP) (@zfd) (@zfe (@zkh) (@zbd) (@zP) (@zff) (@zeA))) (@zbi))) (@zbZ)) (@zgV))) (@zgD))))) (@zca));
            let zkk := (@zbj (@zjO) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zkj));
            let zkl := (@StackProcedure.DegreeCertificate.add (@zb (@zjO) (@zjR)) (@zH (@zjS) (@zjP)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zjO) (@zjR) (@zP) (@zP) (@zkj) (@StackProcedure.DegreeCertificate.add (@zjQ) (@zF) (@zP) (@zbd) (@zbh (@zjP) (@zbd) (@zP) (@zbi) (@zkk)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zjS) (@zjP) (@zP) (@zP) (@zcj) (@zkk)));
            let zkm := (@zbj (@zjJ) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zkl)); let zkn := (@zbS (@zdl)); let zko := (@zB (@zbG)); let zkp := (@zz (@zko)); let zkq := (@zb (@zkp) (@zF)); let zkr := (@zbj (@zbG) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zcj));
            let zks := (@StackProcedure.DegreeCertificate.add (@zb (@zbG) (@zkq)) (@zH (@zgx) (@zko)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zbG) (@zkq) (@zP) (@zP) (@zcj) (@StackProcedure.DegreeCertificate.add (@zkp) (@zF) (@zP) (@zbd) (@zbh (@zko) (@zbd) (@zP) (@zbi) (@zkr)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zgx) (@zko) (@zP) (@zP) (@zeA) (@zkr)));
            let zkt := (@StackProcedure.DegreeCertificate.add (@zb (@zjJ) (@zjM)) (@zH (@zjN) (@zjK)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zjJ) (@zjM) (@zP) (@zP) (@zkl) (@StackProcedure.DegreeCertificate.add (@zjL) (@zF) (@zP) (@zbd) (@zbh (@zjK) (@zbd) (@zP) (@zbi) (@zkm)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zjN) (@zjK) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zbR (@zkn)) (@zbX) (@zP) (@zbd) (@zba (@zkn) (@zP) (@zP) (@zbe) (@zbY (@zdl) (@zbd) (@zP) (@zbf) (@zks))) (@zca)) (@zkm)));
            let zku := (@zbj (@zjE) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zkt));
            let zkv := (@zdB (@zH (@zjr) (@zdy)) (@zP) (@zP) (@zdL) (@StackProcedure.DegreeCertificate.comp (@zjr) (@zdy) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zb (@zjE) (@zjH)) (@zH (@zjI) (@zjF)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zjE) (@zjH) (@zP) (@zP) (@zkt) (@StackProcedure.DegreeCertificate.add (@zjG) (@zF) (@zP) (@zbd) (@zbh (@zjF) (@zbd) (@zP) (@zbi) (@zku)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zjI) (@zjF) (@zP) (@zP) (@zcj) (@zku))) (@zdK)));
            let zkw := (@zbj (@zjm) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zkv));
            let zkx := (@StackProcedure.DegreeCertificate.add (@zb (@ziv) (@ziy)) (@zH (@ziz) (@ziw)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@ziv) (@ziy) (@zP) (@zP) (@zji) (@StackProcedure.DegreeCertificate.add (@zix) (@zF) (@zP) (@zbd) (@zbh (@ziw) (@zbd) (@zP) (@zbi) (@zjj)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@ziz) (@ziw) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zbR (@zjl)) (@zbX) (@zP) (@zbd) (@zba (@zjl) (@zP) (@zP) (@zbe) (@zbY (@zjk) (@zbd) (@zP) (@zbf) (@StackProcedure.DegreeCertificate.add (@zb (@zjm) (@zjp)) (@zH (@zjq) (@zjn)) (@zP) (@zbd) (@StackProcedure.DegreeCertificate.add (@zjm) (@zjp) (@zP) (@zP) (@zkv) (@StackProcedure.DegreeCertificate.add (@zjo) (@zF) (@zP) (@zbd) (@zbh (@zjn) (@zbd) (@zP) (@zbi) (@zkw)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zjq) (@zjn) (@zbd) (@zP) (@StackProcedure.DegreeCertificate.c (@zcq (@zcr (@zhu (@_root_.List.nil.{0} Bool))) (@zP))) (@zkw))))) (@zca)) (@zjj)));
            let zky := (@zbj (@zir) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@zkx)); let zkz := (@zhQ (@zhH)); let zkA := (@zeZ (@zkz));
            let zkB := (@StackProcedure.DegreeCertificate.add (@zb (@zdm) (@zdp)) (@zH (@zdr) (@zdn)) (@zP) (@zE) (@StackProcedure.DegreeCertificate.add (@zdm) (@zdp) (@zP) (@zP) (@zeM) (@StackProcedure.DegreeCertificate.add (@zdo) (@zF) (@zP) (@zbd) (@zbh (@zdn) (@zbd) (@zP) (@zbi) (@zeN)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zdr) (@zdn) (@zE) (@zP) (@StackProcedure.DegreeCertificate.add (@zb (@zeO) (@zeT)) (@zv (@zeU)) (@zE) (@zbd) (@StackProcedure.DegreeCertificate.add (@zeO) (@zeT) (@zP) (@zE) (@StackProcedure.DegreeCertificate.mul (@zbX) (@zA) (@zbd) (@zP) (@zca) (@StackProcedure.DegreeCertificate.x)) (@StackProcedure.DegreeCertificate.mul (@zA) (@zeS) (@zP) (@zP) (@StackProcedure.DegreeCertificate.x) (@StackProcedure.DegreeCertificate.add (@zeR) (@zcR) (@zP) (@zbd) (@StackProcedure.DegreeCertificate.comp (@zeQ) (@zcT) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zeW (@zfb)) (@zy) (@zP) (@zbd) (@zfc (@zfb) (@zP) (@zP) (@zfd) (@zfe (@zfa) (@zbd) (@zP) (@zff) (@StackProcedure.DegreeCertificate.add (@zb (@zfn) (@zfq)) (@zH (@zfP) (@zfo)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zfn) (@zfq) (@zP) (@zP) (@zhr) (@StackProcedure.DegreeCertificate.add (@zfp) (@zF) (@zP) (@zbd) (@zbh (@zfo) (@zbd) (@zP) (@zbi) (@zhs)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zfP) (@zfo) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zb (@zhx) (@zhA)) (@zH (@zhI) (@zhy)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zhx) (@zhA) (@zbd) (@zP) (@zbl) (@StackProcedure.DegreeCertificate.add (@zhz) (@zF) (@zP) (@zbd) (@zbh (@zhy) (@zbd) (@zP) (@zbi) (@zhL)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zhI) (@zhy) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zb (@zhP) (@zhR)) (@zcR) (@zP) (@zbd) (@StackProcedure.DegreeCertificate.add (@zhP) (@zhR) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zeW (@zhT)) (@zy) (@zP) (@zbd) (@zfc (@zhT) (@zP) (@zP) (@zfd) (@zfe (@zhS) (@zbd) (@zP) (@zff) (@zhY (@zH (@zhZ) (@zhV)) (@zP) (@zP) (@zib) (@StackProcedure.DegreeCertificate.comp (@zhZ) (@zhV) (@zP) (@zP) (@zdB (@zH (@zid) (@zdy)) (@zP) (@zP) (@zdL) (@StackProcedure.DegreeCertificate.comp (@zid) (@zdy) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zb (@zir) (@ziu)) (@zbH (@zis)) (@zP) (@zP) (@StackProcedure.DegreeCertificate.add (@zir) (@ziu) (@zP) (@zP) (@zkx) (@StackProcedure.DegreeCertificate.add (@zit) (@zF) (@zP) (@zbd) (@zbh (@zis) (@zbd) (@zP) (@zbi) (@zky)) (@zbl))) (@zcd (@zis) (@zP) (@zP) (@zcj) (@zky))) (@zdK))) (@zia))))) (@zbi)) (@StackProcedure.DegreeCertificate.add (@zeW (@zkA)) (@zy) (@zP) (@zbd) (@zfc (@zkA) (@zP) (@zP) (@zfd) (@zfe (@zkz) (@zbd) (@zP) (@zff) (@zhY (@zH (@zeH) (@zhV)) (@zP) (@zbd) (@zib) (@StackProcedure.DegreeCertificate.comp (@zeH) (@zhV) (@zbd) (@zP) (@zbZ) (@zia))))) (@zbi))) (@zbZ)) (@zhL))) (@zhs))))) (@zbi)) (@StackProcedure.DegreeCertificate.add (@zcS) (@zA) (@zP) (@zP) (@zeC) (@StackProcedure.DegreeCertificate.x))) (@zbZ)))) (@StackProcedure.DegreeCertificate.c (@zeU))) (@zeN)));
            let zkC := (@zbj (@zdg) (@zP) (@zE) (@StackProcedure.DegreeCertificate.x) (@zkB));
            (@StackProcedure.DegreeCertificate.add (@zb (@zr) (@zG)) (@zH (@zO) (@zC)) (@zP) (@zE) (@StackProcedure.DegreeCertificate.add (@zr) (@zG) (@zP) (@zP) (@zcx) (@StackProcedure.DegreeCertificate.add (@zD) (@zF) (@zP) (@zbd) (@zbh (@zC) (@zbd) (@zP) (@zbi) (@zcy)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zO) (@zC) (@zE) (@zP) (@StackProcedure.DegreeCertificate.add (@zb (@zdg) (@zdj)) (@zH (@zdl) (@zdh)) (@zE) (@zE) (@StackProcedure.DegreeCertificate.add (@zdg) (@zdj) (@zE) (@zE) (@zkB) (@StackProcedure.DegreeCertificate.add (@zdi) (@zF) (@zE) (@zbd) (@zbh (@zdh) (@zbd) (@zE) (@zbi) (@zkC)) (@zbl))) (@StackProcedure.DegreeCertificate.comp (@zdl) (@zdh) (@zP) (@zE) (@zks) (@zkC))) (@zcy)))))))

/-- Actual clean-run time for `listUnaryLength` at degree 2 of its input encoding length. -/
theorem cost_listUnaryLength (ea : α → List Bool) (d : α) (x : List α) :
    (ExactQuantumFactoring.NativeAIG.Emission.listUnaryLength ea d).cost x ≤ (ExactQuantumFactoring.NativeAIG.Emission.listUnaryLength ea d).bound.eval 1*((listCode ea x).length+1)^2 :=
  cost_pow _ _ (by set_option maxRecDepth 40000 in set_option maxHeartbeats 6000000 in exact ((@(let za := (@_root_.Polynomial.{0} Nat (@_root_.Nat.instSemiring)); let zb := (@_root_.HAdd.hAdd.{0, 0, 0} (@za) (@za) (@za) (@_root_.instHAdd.{0} (@za) (@_root_.Polynomial.instAdd.{0} Nat (@_root_.Nat.instSemiring))));
            let zc := (@_root_.List.{0} (@«α»)); let zd := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zc)); let ze := (@_root_.Prod.{0, 0} (@zc)); let zf := (@ze Nat); let zg := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.listCode (@«α») (@«ea»));
            let zh := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.prodCode (@zc)); let zi := (@zh Nat (@zg) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode)); let zj := (@_root_.Prod.mk.{0, 0} (@zc)); let zk := (@zj Nat); let zl := (@_root_.id.{1} (@zc)); let zm := (@_root_.OfNat.ofNat.{0} Nat);
            let zn := (@zm (nat_lit 0) (@_root_.instOfNatNat (nat_lit 0))); let zo := (@(fun (_pt_v2 : (@zc)) => (@zn))); let zp := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.identity (@zc) (@zg));
            let zq := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.constant (@zc) Nat (@zg) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zn));
            let zr := (@zd (@zf) (@zg) (@zi) ((@(fun («a» : (@zc)) => (@zk (@zl (@«a»)) (@zn)))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.pair (@zc) (@zc) Nat (@zg) (@zg) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zl) ((@zo) :) (@zp) (@zq)));
            let zs := (@_root_.HMul.hMul.{0, 0, 0} (@za) (@za) (@za) (@_root_.instHMul.{0} (@za) (@_root_.Polynomial.instMul.{0} Nat (@_root_.Nat.instSemiring)))); let zt := (@_root_.Semiring.toNonAssocSemiring.{0} Nat (@_root_.Nat.instSemiring));
            let zu := (@_root_.Semiring.toNonAssocSemiring.{0} (@za) (@_root_.Polynomial.semiring.{0} Nat (@_root_.Nat.instSemiring)));
            let zv := (@_root_.DFunLike.coe.{1, 1, 1} (@_root_.RingHom.{0, 0} Nat (@za) (@zt) (@zu)) Nat ((@(fun (_pt_v3 : Nat) => (@za))) :) (@_root_.RingHom.instFunLike.{0, 0} Nat (@za) (@zt) (@zu)) (@_root_.Polynomial.C.{0} Nat (@_root_.Nat.instSemiring))); let zw := (@zm (nat_lit 4) (@_root_.instOfNatNat (nat_lit 4)));
            let zx := (@zv (@zw)); let zy := (@zs (@zx)); let zz := (@_root_.Polynomial.X.{0} Nat (@_root_.Nat.instSemiring)); let zA := (@zb (@zz)); let zB := (@zA (@zr)); let zC := (@zy (@zB)); let zD := (@zm (nat_lit 2) (@_root_.instOfNatNat (nat_lit 2))); let zE := (@zv (@zD)); let zF := (@zb (@zC) (@zE));
            let zG := (@_root_.Polynomial.comp.{0} Nat (@_root_.Nat.instSemiring)); let zH := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zf)); let zI := (@zH Nat (@zi)); let zJ := (@zI (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode)); let zK := (@_root_.Prod.{0, 0} (@«α»)); let zL := (@zK Nat);
            let zM := (@_root_.Prod.snd.{0, 0} (@«α»)); let zN := (@zM Nat); let zO := (@_root_.Function.comp.{1, 1, 1} (@zL) Nat Nat (@_root_.Nat.succ) (@zN)); let zP := (@_root_.Prod.mk.{0, 0} (@«α»)); let zQ := (@zP Nat); let zR := (@_root_.Prod.snd.{0, 0} (@zc)); let zS := (@zR Nat); let zT := (@_root_.Prod.fst.{0, 0} (@zc));
            let zU := (@zT Nat); let zV := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.prodCode (@«α»)); let zW := (@zV Nat (@«ea») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode)); let zX := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.second (@«α»));
            let zY := (@zX Nat (@«ea») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode));
            let zZ := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.comp (@zL) Nat Nat (@zW) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zN) (@_root_.Nat.succ) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.unarySuccessor) (@zY));
            let zba := (@_root_.OAI.ExactQuantumFactoring.NativeAIG.Emission.unaryLengthFoldBound (@«α») (@«ea»));
            let zbb := (@zJ ((@(fun («x» : (@zf)) => (@_root_.List.foldl.{0, 0} Nat (@«α») ((@(fun («b» : Nat) => (@(fun (_pt_v6 : (@«α»)) => (@zO (@zQ (@_pt_v6) (@«b»))))))) :) (@zS (@«x»)) (@zU (@«x»))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.foldList (@«α») Nat (@«ea») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zO) (@«d») (@zZ) (@zz) (@zba)));
            let zbc := (@zm (nat_lit 1) (@_root_.instOfNatNat (nat_lit 1))); let zbd := (@ze (@zc)); let zbe := (@zh (@zc) (@zg) (@zg)); let zbf := (@zj (@zc)); let zbg := (@zd (@zbd) (@zg) (@zbe) ((@(fun (_pt_v7 : (@zc)) => (@zbf (@_pt_v7) (@_pt_v7)))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.duplicate (@zc) (@zg)));
            let zbh := (@zA (@zbg)); let zbi := (@zy (@zbh)); let zbj := (@zb (@zbi) (@zE)); let zbk := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zbd)); let zbl := (@zT (@zc)); let zbm := (@zR (@zc));
            let zbn := (@zbk (@zf) (@zbe) (@zi) ((@(fun (_pt_v8 : (@zbd)) => (@zk (@zl (@zbl (@_pt_v8))) (@zo (@zbm (@_pt_v8)))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.parallel (@zc) (@zc) (@zc) (@zg) (@zg) (@zg) (@zl) Nat (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) ((@zo) :) (@zp) (@zq)));
            let zbo := (@zm (nat_lit 14) (@_root_.instOfNatNat (nat_lit 14))); let zbp := (@zv (@zbo)); let zbq := (@zs (@zbp) (@zz)); let zbr := (@StackProcedure.DegreeCertificate.add (@zbq)); let zbs := (@zm (nat_lit 8) (@_root_.instOfNatNat (nat_lit 8))); let zbt := (@zv (@zbs));
            let zbu := (@StackProcedure.DegreeCertificate.mul (@zbp) (@zz) (@zn) (@zbc) (@StackProcedure.DegreeCertificate.c (@zbo)) (@StackProcedure.DegreeCertificate.x)); let zbv := (@StackProcedure.DegreeCertificate.c (@zbs)); let zbw := (@zbr (@zbt) (@zbc) (@zn) (@zbu) (@zbv)); let zbx := (@StackProcedure.DegreeCertificate.mul (@zx));
            let zby := (@StackProcedure.DegreeCertificate.c (@zw)); let zbz := (@StackProcedure.DegreeCertificate.add (@zz)); let zbA := (@zbz (@zbg) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zbw)); let zbB := (@StackProcedure.DegreeCertificate.c (@zD)); let zbC := (@_root_.Prod.{0, 0} Nat); let zbD := (@zbC (@zc));
            let zbE := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.prodCode Nat); let zbF := (@zbE (@zc) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zg)); let zbG := (@zbk (@zbD) (@zbe) (@zbF)); let zbH := (@_root_.Function.comp.{1, 1, 1} (@zbd) (@zbd)); let zbI := (@_root_.Prod.mk.{0, 0} Nat);
            let zbJ := (@zbI (@zc)); let zbK := (@(fun (_pt_v9 : (@zbd)) => (@zbJ (@zo (@zbl (@_pt_v9))) (@zbm (@_pt_v9))))); let zbL := (@_root_.Prod.swap.{0, 0} (@zc)); let zbM := (@zbL (@zc)); let zbN := (@(fun (_pt_v10 : (@zbd)) => (@zbf (@zl (@zbl (@_pt_v10))) (@zbm (@_pt_v10))))); let zbO := (@zbH (@zbd) (@zbM) ((@zbN) :));
            let zbP := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.comp (@zbd) (@zbd)); let zbQ := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.left (@zc)); let zbR := (@zbQ Nat (@zc) (@zg) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) ((@zo) :) (@zq) (@zg));
            let zbS := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.swap (@zc)); let zbT := (@zbS (@zc) (@zg) (@zg)); let zbU := (@zbQ (@zc) (@zc) (@zg) (@zg) (@zl) (@zp) (@zg)); let zbV := (@zbP (@zbd) (@zbe) (@zbe) (@zbe) ((@zbN) :) (@zbM) (@zbT) (@zbU));
            let zbW := (@zbG (@zbH (@zbD) ((@zbK) :) (@zbO)) (@zbP (@zbD) (@zbe) (@zbe) (@zbF) (@zbO) ((@zbK) :) (@zbR) (@zbV))); let zbX := (@zA (@zbW)); let zbY := (@zy (@zbX)); let zbZ := (@zb (@zbY) (@zE)); let zca := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zbD)); let zcb := (@_root_.Prod.swap.{0, 0} Nat);
            let zcc := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.swap Nat); let zcd := (@zca (@zf) (@zbF) (@zi) (@zcb (@zc)) (@zcc (@zc) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zg))); let zce := (@zG (@zcd)); let zcf := (@zbk (@zbd) (@zbe) (@zbe)); let zcg := (@zcf (@zbO) (@zbV));
            let zch := (@zA (@zcg)); let zci := (@zy (@zch)); let zcj := (@zb (@zci) (@zE)); let zck := (@zbG ((@zbK) :) (@zbR)); let zcl := (@zcf ((@zbN) :) (@zbU)); let zcm := (@zA (@zcl)); let zcn := (@zy (@zcm)); let zco := (@zb (@zcn) (@zE)); let zcp := (@zcf (@zbM) (@zbT)); let zcq := (@zb (@zbq)); let zcr := (@zs (@zbt));
            let zcs := (@zd (@zc) (@zg) (@zg)); let zct := (@zcs (@zl) (@zp)); let zcu := (@zcr (@zct)); let zcv := (@zm (nat_lit 11) (@_root_.instOfNatNat (nat_lit 11))); let zcw := (@zv (@zcv)); let zcx := (@StackProcedure.DegreeCertificate.mul (@zbt)); let zcy := (@StackProcedure.DegreeCertificate.numeral (nat_lit 1));
            let zcz := (@StackProcedure.DegreeCertificate.c (@zcv)); let zcA := (@StackProcedure.DegreeCertificate.add (@zcq (@zcu)) (@zcw) (@zbc) (@zn) (@zbr (@zcu) (@zbc) (@zn) (@zbu) (@zcx (@zct) (@zn) (@zn) (@zbv) (@zcy))) (@zcz)); let zcB := (@zbz (@zcl) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zcA));
            let zcC := (@zm (nat_lit 7) (@_root_.instOfNatNat (nat_lit 7))); let zcD := (@zv (@zcC)); let zcE := (@StackProcedure.DegreeCertificate.add (@zs (@zcD) (@zz))); let zcF := (@StackProcedure.DegreeCertificate.c (@zcC));
            let zcG := (@StackProcedure.DegreeCertificate.mul (@zcD) (@zz) (@zn) (@zbc) (@zcF) (@StackProcedure.DegreeCertificate.x)); let zcH := (@zcE (@zcw) (@zbc) (@zn) (@zcG) (@zcz));
            let zcI := (@StackProcedure.DegreeCertificate.add (@zb (@zcl) (@zco)) (@zG (@zcp) (@zcm)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zcl) (@zco) (@zbc) (@zbc) (@zcA) (@StackProcedure.DegreeCertificate.add (@zcn) (@zE) (@zbc) (@zn) (@zbx (@zcm) (@zn) (@zbc) (@zby) (@zcB)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zcp) (@zcm) (@zbc) (@zbc) (@zcH) (@zcB)));
            let zcJ := (@zbz (@zcg) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zcI)); let zcK := (@zd Nat); let zcL := (@zcK (@zg) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) ((@zo) :) (@zq)); let zcM := (@zcr (@zcL)); let zcN := (@zs (@zE) (@zz)); let zcO := (@StackProcedure.DegreeCertificate.add (@zcN));
            let zcP := (@_root_.HAdd.hAdd.{0, 0, 0} Nat Nat Nat (@_root_.instHAdd.{0} Nat (@_root_.instAddNat))); let zcQ := (@_root_.List.length.{0} Bool); let zcR := (@zcP (@zcQ (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode (@zn))) (@zD));
            let zcS := (@StackProcedure.DegreeCertificate.mul (@zE) (@zz) (@zn) (@zbc) (@zbB) (@StackProcedure.DegreeCertificate.x));
            let zcT := (@StackProcedure.DegreeCertificate.add (@zb (@zcg) (@zcj)) (@zG (@zck) (@zch)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zcg) (@zcj) (@zbc) (@zbc) (@zcI) (@StackProcedure.DegreeCertificate.add (@zci) (@zE) (@zbc) (@zn) (@zbx (@zch) (@zn) (@zbc) (@zby) (@zcJ)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zck) (@zch) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zcq (@zcM)) (@zcw) (@zbc) (@zn) (@zbr (@zcM) (@zbc) (@zbc) (@zbu) (@zcx (@zcL) (@zn) (@zbc) (@zbv) (@zcO (@zv (@zcR)) (@zbc) (@zn) (@zcS) (@StackProcedure.DegreeCertificate.c (@zcR))))) (@zcz)) (@zcJ)));
            let zcU := (@zbz (@zbW) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zcT)); let zcV := (@StackProcedure.DegreeCertificate.comp (@zcd));
            let zcW := (@StackProcedure.DegreeCertificate.add (@zb (@zbg) (@zbj)) (@zG (@zbn) (@zbh)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zbg) (@zbj) (@zbc) (@zbc) (@zbw) (@StackProcedure.DegreeCertificate.add (@zbi) (@zE) (@zbc) (@zn) (@zbx (@zbh) (@zn) (@zbc) (@zby) (@zbA)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zbn) (@zbh) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zb (@zbW) (@zbZ)) (@zce (@zbX)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zbW) (@zbZ) (@zbc) (@zbc) (@zcT) (@StackProcedure.DegreeCertificate.add (@zbY) (@zE) (@zbc) (@zn) (@zbx (@zbX) (@zn) (@zbc) (@zby) (@zcU)) (@zbB))) (@zcV (@zbX) (@zbc) (@zbc) (@zcH) (@zcU))) (@zbA)));
            let zcX := (@zbz (@zr) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zcW)); let zcY := (@zH (@zf)); let zcZ := (@zcY (@zi) (@zi)); let zda := (@_root_.Function.comp.{1, 1, 1} (@zf)); let zdb := (@zbC (@zf)); let zdc := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.listScan (@«α») Nat (@zO));
            let zdd := (@_root_.Prod.fst.{0, 0} Nat); let zde := (@(fun (_pt_v11 : (@zdb)) => (@_root_.Nat.iterate.{1} (@zf) (@zdc) (@zdd (@zf) (@_pt_v11)) (@_root_.Prod.snd.{0, 0} Nat (@zf) (@_pt_v11))))); let zdf := (@zbI (@zf)); let zdg := (@zda (@zc)); let zdh := (@(fun (_pt_v13 : (@zc)) => (@zcQ (@zg (@_pt_v13)))));
            let zdi := (@zdg Nat ((@zdh) :) (@zU)); let zdj := (@_root_.id.{1} (@zf)); let zdk := (@(fun (_pt_v12 : (@zf)) => (@zdf (@zdi (@_pt_v12)) (@zdj (@_pt_v12))))); let zdl := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.comp (@zf));
            let zdm := (@(fun («n» : Nat) => (@_root_.List.replicate.{0} Bool (@«n») (@_root_.Bool.true)))); let zdn := (@zbE (@zf) ((@zdm) :) (@zi)); let zdo := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listScanP (@«α») Nat (@«ea») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zO) (@«d») (@zZ));
            let zdp := (@_root_.OfNat.ofNat.{0} (@za) (nat_lit 1) (@_root_.One.toOfNat1.{0} (@za) (@_root_.Polynomial.instOne.{0} Nat (@_root_.Nat.instSemiring)))); let zdq := (@zb (@zcN) (@zdp)); let zdr := (@zb (@zdq) (@zz));
            let zds := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.iterate (@zf) (@zi) (@zdc) (@zdo) (@zdr) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.foldList._proof_3 (@«α») Nat (@«ea») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zO) (@zz) (@zba)));
            let zdt := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.pair (@zf)); let zdu := (@zdl (@zc)); let zdv := (@_root_.List.{0} Bool); let zdw := (@_root_.id.{1} (@zdv)); let zdx := (@(fun (_pt_v15 : (@zc)) => (@zdw (@zg (@_pt_v15)))));
            let zdy := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.precompose (@zdv) Nat (@zc) (@zdw) ((@zdm) :) (@zcQ) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.length) (@zg)); let zdz := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.first (@zc));
            let zdA := (@zdz Nat (@zg) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode)); let zdB := (@zdu Nat (@zi) ((@zdx) :) ((@zdm) :) (@zU) ((@zdh) :) (@zdy) (@zdA)); let zdC := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.identity (@zf) (@zi));
            let zdD := (@zdt Nat (@zf) (@zi) ((@zdm) :) (@zi) (@zdi) (@zdj) (@zdB) (@zdC)); let zdE := (@zcZ (@zda (@zdb) (@zf) ((@zde) :) ((@zdk) :)) (@zdl (@zdb) (@zf) (@zi) (@zdn) (@zi) ((@zdk) :) ((@zde) :) (@zds) (@zdD))); let zdF := (@zA (@zdE)); let zdG := (@zy (@zdF)); let zdH := (@zb (@zdG) (@zE));
            let zdI := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.second (@zc) Nat (@zg) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode)); let zdJ := (@zJ (@zS) (@zdI)); let zdK := (@zH (@zdb) (@zi) (@zdn) ((@zdk) :) (@zdD)); let zdL := (@zA (@zdK)); let zdM := (@zy (@zdL)); let zdN := (@zb (@zdM) (@zE));
            let zdO := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zdb)); let zdP := (@zdO (@zf) (@zdn) (@zi) ((@zde) :) (@zds)); let zdQ := (@_root_.Prod.{0, 0} (@zf)); let zdR := (@zdQ (@zf)); let zdS := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.prodCode (@zf)); let zdT := (@zdS (@zf) (@zi) (@zi));
            let zdU := (@_root_.Prod.mk.{0, 0} (@zf)); let zdV := (@zH (@zdR) (@zi) (@zdT) ((@(fun (_pt_v16 : (@zf)) => (@zdU (@zf) (@_pt_v16) (@_pt_v16)))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.duplicate (@zf) (@zi))); let zdW := (@zA (@zdV)); let zdX := (@zy (@zdW)); let zdY := (@zb (@zdX) (@zE));
            let zdZ := (@StackProcedure.DegreeCertificate.add (@zb (@zdV) (@zdY))); let zea := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zdR)); let zeb := (@zea (@zdb) (@zdT) (@zdn)); let zec := (@_root_.Prod.fst.{0, 0} (@zf)); let zed := (@zec (@zf)); let zee := (@_root_.Prod.snd.{0, 0} (@zf));
            let zef := (@zee (@zf)); let zeg := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.parallel (@zf)); let zeh := (@zeb ((@(fun (_pt_v17 : (@zdR)) => (@zdf (@zdi (@zed (@_pt_v17))) (@zdj (@zef (@_pt_v17)))))) :) (@zeg Nat (@zf) (@zi) ((@zdm) :) (@zi) (@zdi) (@zf) (@zi) (@zdj) (@zdB) (@zdC)));
            let zei := (@zbz (@zdV) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zbw)); let zej := (@StackProcedure.DegreeCertificate.add (@zdV) (@zdY) (@zbc) (@zbc) (@zbw) (@StackProcedure.DegreeCertificate.add (@zdX) (@zE) (@zbc) (@zn) (@zbx (@zdW) (@zn) (@zbc) (@zby) (@zei)) (@zbB))); let zek := (@zdQ Nat);
            let zel := (@zdS Nat (@zi) ((@zdm) :)); let zem := (@zea (@zek) (@zdT) (@zel)); let zen := (@_root_.Function.comp.{1, 1, 1} (@zdR)); let zeo := (@(fun (_pt_v18 : (@zek)) => (@zdU Nat (@zdj (@zec Nat (@_pt_v18))) (@zee Nat (@_pt_v18))))); let zep := (@zcb (@zf));
            let zeq := (@(fun (_pt_v19 : (@zdR)) => (@zdf (@zdi (@zed (@_pt_v19))) (@zef (@_pt_v19))))); let zer := (@zen (@zdb) (@zek) (@zep) ((@zeq) :)); let zes := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.comp (@zdR)); let zet := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.left (@zf));
            let zeu := (@zet (@zf)); let zev := (@zeu Nat (@zi) (@zi) (@zdj) (@zdC) ((@zdm) :)); let zew := (@zcc (@zf) ((@zdm) :) (@zi)); let zex := (@zet Nat); let zey := (@zex (@zf) (@zi) ((@zdm) :) (@zdi) (@zdB) (@zi)); let zez := (@zes (@zdb) (@zek) (@zdT) (@zdn) (@zel) ((@zeq) :) (@zep) (@zew) (@zey));
            let zeA := (@zem (@zen (@zek) (@zek) ((@zeo) :) (@zer)) (@zes (@zek) (@zek) (@zdT) (@zel) (@zel) (@zer) ((@zeo) :) (@zev) (@zez))); let zeB := (@zA (@zeA)); let zeC := (@zy (@zeB)); let zeD := (@zb (@zeC) (@zE)); let zeE := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zek));
            let zeF := (@_root_.Prod.swap.{0, 0} (@zf)); let zeG := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.swap (@zf)); let zeH := (@zeE (@zdb) (@zel) (@zdn) (@zeF Nat) (@zeG Nat (@zi) ((@zdm) :))); let zeI := (@zem (@zer) (@zez)); let zeJ := (@zA (@zeI)); let zeK := (@zy (@zeJ)); let zeL := (@zb (@zeK) (@zE));
            let zeM := (@zeE (@zek) (@zel) (@zel) ((@zeo) :) (@zev)); let zeN := (@zeb ((@zeq) :) (@zey)); let zeO := (@zA (@zeN)); let zeP := (@zy (@zeO)); let zeQ := (@zb (@zeP) (@zE)); let zeR := (@zdO (@zek) (@zdn) (@zel) (@zep) (@zew)); let zeS := (@zI ((@zdm) :) (@zdi) (@zdB)); let zeT := (@zcr (@zeS)); let zeU := (@zH (@zc) (@zi));
            let zeV := (@zeU ((@zdx) :) (@zU) (@zdA)); let zeW := (@zA (@zeV)); let zeX := (@zy (@zeW)); let zeY := (@zb (@zeX) (@zE)); let zeZ := (@zcK ((@zdx) :) ((@zdm) :) ((@zdh) :) (@zdy)); let zfa := (@zcE (@zcD) (@zbc) (@zn) (@zcG) (@zcF)); let zfb := (@zbz (@zeV) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zfa));
            let zfc := (@zcO (@zdp) (@zbc) (@zn) (@zcS) (@zcy));
            let zfd := (@StackProcedure.DegreeCertificate.add (@zcq (@zeT)) (@zcw) (@zbc) (@zn) (@zbr (@zeT) (@zbc) (@zbc) (@zbu) (@zcx (@zeS) (@zn) (@zbc) (@zbv) (@StackProcedure.DegreeCertificate.add (@zb (@zeV) (@zeY)) (@zG (@zeZ) (@zeW)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zeV) (@zeY) (@zbc) (@zbc) (@zfa) (@StackProcedure.DegreeCertificate.add (@zeX) (@zE) (@zbc) (@zn) (@zbx (@zeW) (@zn) (@zbc) (@zby) (@zfb)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zeZ) (@zeW) (@zbc) (@zbc) (@zfc) (@zfb))))) (@zcz));
            let zfe := (@zbz (@zeN) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zfd));
            let zff := (@StackProcedure.DegreeCertificate.add (@zb (@zeN) (@zeQ)) (@zG (@zeR) (@zeO)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zeN) (@zeQ) (@zbc) (@zbc) (@zfd) (@StackProcedure.DegreeCertificate.add (@zeP) (@zE) (@zbc) (@zn) (@zbx (@zeO) (@zn) (@zbc) (@zby) (@zfe)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zeR) (@zeO) (@zbc) (@zbc) (@zcH) (@zfe)));
            let zfg := (@zbz (@zeI) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zff)); let zfh := (@zcZ (@zdj) (@zdC)); let zfi := (@zcr (@zfh)); let zfj := (@StackProcedure.DegreeCertificate.add (@zcq (@zfi)) (@zcw) (@zbc) (@zn) (@zbr (@zfi) (@zbc) (@zn) (@zbu) (@zcx (@zfh) (@zn) (@zn) (@zbv) (@zcy))) (@zcz));
            let zfk := (@StackProcedure.DegreeCertificate.add (@zb (@zeI) (@zeL)) (@zG (@zeM) (@zeJ)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zeI) (@zeL) (@zbc) (@zbc) (@zff) (@StackProcedure.DegreeCertificate.add (@zeK) (@zE) (@zbc) (@zn) (@zbx (@zeJ) (@zn) (@zbc) (@zby) (@zfg)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zeM) (@zeJ) (@zbc) (@zbc) (@zfj) (@zfg)));
            let zfl := (@zbz (@zeA) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zfk));
            let zfm := (@zdZ (@zG (@zeh) (@zdW)) (@zbc) (@zbc) (@zej) (@StackProcedure.DegreeCertificate.comp (@zeh) (@zdW) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zb (@zeA) (@zeD)) (@zG (@zeH) (@zeB)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zeA) (@zeD) (@zbc) (@zbc) (@zfk) (@StackProcedure.DegreeCertificate.add (@zeC) (@zE) (@zbc) (@zn) (@zbx (@zeB) (@zn) (@zbc) (@zby) (@zfl)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zeH) (@zeB) (@zbc) (@zbc) (@zcH) (@zfl))) (@zei)));
            let zfn := (@zbz (@zdK) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zfm)); let zfo := (@zs (@zcw) (@zz)); let zfp := (@zcZ (@zdc)); let zfq := (@zfp (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.inplace (@zf) (@zi) (@zdc) (@zdo))); let zfr := (@zG (@zfq) (@zdr)); let zfs := (@zb (@zfr) (@zdp));
            let zft := (@zs (@zz) (@zfs)); let zfu := (@zm (nat_lit 9) (@_root_.instOfNatNat (nat_lit 9))); let zfv := (@zcr (@zz)); let zfw := (@zb (@zfv)); let zfx := (@zm (nat_lit 5) (@_root_.instOfNatNat (nat_lit 5))); let zfy := (@zv (@zfx)); let zfz := (@zs (@zfy)); let zfA := (@zfp (@zdo)); let zfB := (@zfz (@zfA));
            let zfC := (@StackProcedure.DegreeCertificate.add (@zfv)); let zfD := (@zcx (@zz) (@zn) (@zbc) (@zbv) (@StackProcedure.DegreeCertificate.x)); let zfE := (@StackProcedure.DegreeCertificate.mul (@zfy)); let zfF := (@StackProcedure.DegreeCertificate.c (@zfx)); let zfG := (@_root_.Prod.{0, 0} Bool (@zf));
            let zfH := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.prodCode Bool (@zf) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zi)); let zfI := (@_root_.Prod.mk.{0, 0} Bool (@zf)); let zfJ := (@_root_.List.isEmpty.{0} (@«α»)); let zfK := (@zdg Bool (@zfJ) (@zU));
            let zfL := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listEmpty (@«α») (@«ea»)); let zfM := (@zdu Bool (@zi) (@zg) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zU) (@zfJ) (@zfL) (@zdA));
            let zfN := (@zH (@zfG) (@zi) (@zfH) ((@(fun (_pt_v20 : (@zf)) => (@zfI (@zfK (@_pt_v20)) (@zdj (@_pt_v20))))) :) (@zdt Bool (@zf) (@zi) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zi) (@zfK) (@zdj) (@zfM) (@zdC))); let zfO := (@zA (@zfN)); let zfP := (@zy (@zfO)); let zfQ := (@zb (@zfP) (@zE));
            let zfR := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zfG)); let zfS := (@zfR (@zf)); let zfT := (@_root_.ite.{1} (@zf)); let zfU := (@_root_.Eq.{1} Bool); let zfV := (@_root_.Prod.fst.{0, 0} Bool (@zf)); let zfW := (@_root_.Prod.snd.{0, 0} Bool (@zf)); let zfX := (@_root_.List.tail.{0} (@«α»));
            let zfY := (@zdg (@zc) (@zfX) (@zU)); let zfZ := (@(fun («xs» : (@zc)) => (@_root_.List.headD.{0} (@«α») (@«xs») (@«d»)))); let zga := (@zdg (@«α») ((@zfZ) :) (@zU)); let zgb := (@(fun (_pt_v22 : (@zf)) => (@zQ (@zga (@_pt_v22)) (@zS (@_pt_v22))))); let zgc := (@zda (@zL) Nat (@zO) ((@zgb) :));
            let zgd := (@(fun (_pt_v24 : (@zf)) => (@zk (@zfY (@_pt_v24)) (@zgc (@_pt_v24))))); let zge := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listTail (@«α») (@«ea»)); let zgf := (@zdu (@zc) (@zi) (@zg) (@zg) (@zU) (@zfX) (@zge) (@zdA));
            let zgg := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listHead (@«α») (@«ea») (@«d»)); let zgh := (@zdu (@«α») (@zi) (@zg) (@«ea») (@zU) ((@zfZ) :) (@zgg) (@zdA)); let zgi := (@zdt (@«α») Nat (@zi) (@«ea») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zga) (@zS) (@zgh) (@zdI));
            let zgj := (@zdl (@zL) Nat (@zi) (@zW) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) ((@zgb) :) (@zO) (@zZ) (@zgi)); let zgk := (@zdt (@zc) Nat (@zi) (@zg) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zfY) (@zgc) (@zgf) (@zgj));
            let zgl := (@zfS (@zfH) (@zi) ((@(fun (_pt_v21 : (@zfG)) => (@(let zgm := (@zfV (@_pt_v21)); let zgn := (@zfW (@_pt_v21));
            (@zfT (@zfU (@zgm) (@_root_.Bool.true)) (@_root_.instDecidableEqBool (@zgm) (@_root_.Bool.true)) (@zdj (@zgn)) (@zk (@zfY (@zgn)) (@zgc (@zgn)))))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.choose (@zf) (@zf) (@zi) (@zi) ((@zgd) :) (@zdj) (@zgk) (@zdC))); let zgo := (@zea (@zfG) (@zdT) (@zfH));
            let zgp := (@zgo ((@(fun (_pt_v25 : (@zdR)) => (@zfI (@zfK (@zed (@_pt_v25))) (@zdj (@zef (@_pt_v25)))))) :) (@zeg Bool (@zf) (@zi) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zi) (@zfK) (@zf) (@zi) (@zdj) (@zfM) (@zdC))); let zgq := (@zdQ Bool);
            let zgr := (@zdS Bool (@zi) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode)); let zgs := (@zea (@zgq) (@zdT) (@zgr)); let zgt := (@(fun (_pt_v26 : (@zgq)) => (@zdU Bool (@zdj (@zec Bool (@_pt_v26))) (@zee Bool (@_pt_v26))))); let zgu := (@_root_.Prod.swap.{0, 0} Bool (@zf));
            let zgv := (@(fun (_pt_v27 : (@zdR)) => (@zfI (@zfK (@zed (@_pt_v27))) (@zef (@_pt_v27))))); let zgw := (@zen (@zfG) (@zgq) (@zgu) ((@zgv) :)); let zgx := (@zeu Bool (@zi) (@zi) (@zdj) (@zdC) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode));
            let zgy := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.swap Bool (@zf) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zi)); let zgz := (@zet Bool (@zf) (@zi) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zfK) (@zfM) (@zi));
            let zgA := (@zes (@zfG) (@zgq) (@zdT) (@zfH) (@zgr) ((@zgv) :) (@zgu) (@zgy) (@zgz)); let zgB := (@zgs (@zen (@zgq) (@zgq) ((@zgt) :) (@zgw)) (@zes (@zgq) (@zgq) (@zdT) (@zgr) (@zgr) (@zgw) ((@zgt) :) (@zgx) (@zgA))); let zgC := (@zA (@zgB)); let zgD := (@zy (@zgC)); let zgE := (@zb (@zgD) (@zE));
            let zgF := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zgq)); let zgG := (@zgF (@zfG) (@zgr) (@zfH) (@zeF Bool) (@zeG Bool (@zi) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode))); let zgH := (@zgs (@zgw) (@zgA)); let zgI := (@zA (@zgH)); let zgJ := (@zy (@zgI));
            let zgK := (@zb (@zgJ) (@zE)); let zgL := (@zgF (@zgq) (@zgr) (@zgr) ((@zgt) :) (@zgx)); let zgM := (@zgo ((@zgv) :) (@zgz)); let zgN := (@zA (@zgM)); let zgO := (@zy (@zgN)); let zgP := (@zb (@zgO) (@zE)); let zgQ := (@zfR (@zgq) (@zfH) (@zgr) (@zgu) (@zgy));
            let zgR := (@zH Bool (@zi) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zfK) (@zfM)); let zgS := (@zcr (@zgR)); let zgT := (@zeU (@zg)); let zgU := (@zgT (@zU) (@zdA)); let zgV := (@zA (@zgU)); let zgW := (@zy (@zgV)); let zgX := (@zb (@zgW) (@zE));
            let zgY := (@StackProcedure.DegreeCertificate.add (@zb (@zgU) (@zgX))); let zgZ := (@zd Bool (@zg) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zfJ) (@zfL)); let zha := (@zbz (@zgU) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zfa));
            let zhb := (@StackProcedure.DegreeCertificate.add (@zgU) (@zgX) (@zbc) (@zbc) (@zfa) (@StackProcedure.DegreeCertificate.add (@zgW) (@zE) (@zbc) (@zn) (@zbx (@zgV) (@zn) (@zbc) (@zby) (@zha)) (@zbB))); let zhc := (@zK (@zc)); let zhd := (@_root_.Sum.{0, 0} Unit (@zhc)); let zhe := (@zV (@zc) (@«ea») (@zg));
            let zhf := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.sumCode Unit (@zhc) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@zhe));
            let zhg := (@zd (@zhd) (@zg) (@zhf) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.listView (@«α»)) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.listUncons (@«α») (@«ea»))); let zhh := (@zA (@zhg)); let zhi := (@zy (@zhh)); let zhj := (@zb (@zhi) (@zE));
            let zhk := (@StackProcedure.DegreeCertificate.add (@zb (@zhg) (@zhj))); let zhl := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zhd)); let zhm := (@_root_.Sum.elim.{0, 0, 1} Unit (@zhc)); let zhn := (@(fun (_pt_v28 : Unit) => (@_root_.Bool.true)));
            let zho := (@(fun (_pt_v29 : (@zhc)) => (@_root_.Bool.false))); let zhp := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.casesSum Unit (@zhc)); let zhq := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.constant Unit);
            let zhr := (@zhq Bool (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@_root_.Bool.true));
            let zhs := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.constant (@zhc) Bool (@zhe) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@_root_.Bool.false));
            let zht := (@zhl Bool (@zhf) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) (@zhm Bool ((@zhn) :) ((@zho) :)) (@zhp Bool (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@zhe) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) ((@zhn) :) ((@zho) :) (@zhr) (@zhs)));
            let zhu := (@zbz (@zhg) (@zbc) (@zn) (@StackProcedure.DegreeCertificate.x) (@zcy)); let zhv := (@StackProcedure.DegreeCertificate.add (@zhg) (@zhj) (@zn) (@zbc) (@zcy) (@StackProcedure.DegreeCertificate.add (@zhi) (@zE) (@zbc) (@zn) (@zbx (@zhh) (@zn) (@zbc) (@zby) (@zhu)) (@zbB)));
            let zhw := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound Unit); let zhx := (@zhw Bool (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) ((@zhn) :));
            let zhy := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.shared Unit); let zhz := (@zhx (@zhy Bool (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) ((@zhn) :) (@zhr)));
            let zhA := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zhc)); let zhB := (@zhA Bool (@zhe) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) ((@zho) :)); let zhC := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.shared (@zhc));
            let zhD := (@zhB (@zhC Bool (@zhe) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode) ((@zho) :) (@zhs))); let zhE := (@zhx (@zhr)); let zhF := (@zfz (@zhE)); let zhG := (@zcP (@zcQ (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode (@_root_.Bool.true))) (@zD)); let zhH := (@zhB (@zhs));
            let zhI := (@zfz (@zhH)); let zhJ := (@zcP (@zcQ (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.boolCode (@_root_.Bool.false))) (@zD));
            let zhK := (@StackProcedure.DegreeCertificate.add (@zcq (@zgS)) (@zcw) (@zbc) (@zn) (@zbr (@zgS) (@zbc) (@zbc) (@zbu) (@zcx (@zgR) (@zn) (@zbc) (@zbv) (@zgY (@zG (@zgZ) (@zgV)) (@zbc) (@zbc) (@zhb) (@StackProcedure.DegreeCertificate.comp (@zgZ) (@zgV) (@zbc) (@zbc) (@zhk (@zG (@zht) (@zhh)) (@zbc) (@zbc) (@zhv) (@StackProcedure.DegreeCertificate.comp (@zht) (@zhh) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zb (@zhz) (@zhD)) (@zdp) (@zbc) (@zn) (@StackProcedure.DegreeCertificate.add (@zhz) (@zhD) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zfw (@zhF)) (@zx) (@zbc) (@zn) (@zfC (@zhF) (@zbc) (@zbc) (@zfD) (@zfE (@zhE) (@zn) (@zbc) (@zfF) (@zcO (@zv (@zhG)) (@zbc) (@zn) (@zcS) (@StackProcedure.DegreeCertificate.c (@zhG))))) (@zby)) (@StackProcedure.DegreeCertificate.add (@zfw (@zhI)) (@zx) (@zbc) (@zn) (@zfC (@zhI) (@zbc) (@zbc) (@zfD) (@zfE (@zhH) (@zn) (@zbc) (@zfF) (@zcO (@zv (@zhJ)) (@zbc) (@zn) (@zcS) (@StackProcedure.DegreeCertificate.c (@zhJ))))) (@zby))) (@zcy)) (@zhu))) (@zha))))) (@zcz));
            let zhL := (@zbz (@zgM) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zhK));
            let zhM := (@StackProcedure.DegreeCertificate.add (@zb (@zgM) (@zgP)) (@zG (@zgQ) (@zgN)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zgM) (@zgP) (@zbc) (@zbc) (@zhK) (@StackProcedure.DegreeCertificate.add (@zgO) (@zE) (@zbc) (@zn) (@zbx (@zgN) (@zn) (@zbc) (@zby) (@zhL)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zgQ) (@zgN) (@zbc) (@zbc) (@zcH) (@zhL)));
            let zhN := (@zbz (@zgH) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zhM));
            let zhO := (@StackProcedure.DegreeCertificate.add (@zb (@zgH) (@zgK)) (@zG (@zgL) (@zgI)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zgH) (@zgK) (@zbc) (@zbc) (@zhM) (@StackProcedure.DegreeCertificate.add (@zgJ) (@zE) (@zbc) (@zn) (@zbx (@zgI) (@zn) (@zbc) (@zby) (@zhN)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zgL) (@zgI) (@zbc) (@zbc) (@zfj) (@zhN)));
            let zhP := (@zbz (@zgB) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zhO));
            let zhQ := (@zdZ (@zG (@zgp) (@zdW)) (@zbc) (@zbc) (@zej) (@StackProcedure.DegreeCertificate.comp (@zgp) (@zdW) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zb (@zgB) (@zgE)) (@zG (@zgG) (@zgC)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zgB) (@zgE) (@zbc) (@zbc) (@zhO) (@StackProcedure.DegreeCertificate.add (@zgD) (@zE) (@zbc) (@zn) (@zbx (@zgC) (@zn) (@zbc) (@zby) (@zhP)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zgG) (@zgC) (@zbc) (@zbc) (@zcH) (@zhP))) (@zei)));
            let zhR := (@zbz (@zfN) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zhQ)); let zhS := (@_root_.List.cons.{0} Bool); let zhT := (@zhS (@_root_.Bool.false)); let zhU := (@(fun (_pt_v31 : (@zfG)) => (@zhS (@zfV (@_pt_v31)) (@zhT (@zi (@zfW (@_pt_v31)))))));
            let zhV := (@zfR (@zfG) ((@(fun (_pt_v30 : (@zfG)) => (@zhS (@_root_.Bool.true) (@zhS (@zfV (@_pt_v30)) (@zhT (@zi (@zfW (@_pt_v30)))))))) :) ((@zhU) :) (@_root_.id.{1} (@zfG)) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.unprefix (@zfG) ((@zhU) :) (@_root_.Bool.true))); let zhW := (@zA (@zhV));
            let zhX := (@zy (@zhW)); let zhY := (@zb (@zhX) (@zE)); let zhZ := (@zda (@zf) (@zf)); let zia := (@zhZ (@zdj) (@zdj)); let zib := (@zhZ ((@zgd) :) (@zdj)); let zic := (@(fun (_pt_v33 : (@zf)) => (@zhT (@zi (@_pt_v33))))); let zid := (@zdl (@zf) (@zf) ((@zic) :) (@zi) (@zi) (@zdj));
            let zie := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.unprefix (@zf) (@zi) (@_root_.Bool.false)); let zif := (@zid ((@zgd) :) (@zgk) (@zie)); let zig := (@zid (@zdj) (@zdC) (@zie)); let zih := (@zfS ((@zhU) :) (@zi) ((@(fun (_pt_v32 : (@zfG)) => (@(let zii := (@zfV (@_pt_v32)); let zij := (@zfW (@_pt_v32));
            (@zfT (@zfU (@zii) (@_root_.Bool.true)) (@_root_.instDecidableEqBool (@zii) (@_root_.Bool.true)) (@zia (@zij)) (@zib (@zij))))))) :) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.chooseBit (@zf) (@zf) ((@zic) :) (@zi) (@zib) (@zia) (@zif) (@zig)));
            let zik := (@zbz (@zhV) (@zbc) (@zn) (@StackProcedure.DegreeCertificate.x) (@zbB)); let zil := (@zcY ((@zic) :) (@zi)); let zim := (@zil (@zib)); let zin := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.shared (@zf) (@zf) ((@zic) :) (@zi)); let zio := (@zim (@zin (@zib) (@zif))); let zip := (@zil (@zia));
            let ziq := (@zip (@zin (@zia) (@zig))); let zir := (@zim (@zif)); let zis := (@zfz (@zir)); let zit := (@zil (@zdj) (@zie)); let ziu := (@zA (@zit)); let ziv := (@zy (@ziu)); let ziw := (@zb (@ziv) (@zE)); let zix := (@StackProcedure.DegreeCertificate.add (@zb (@zit) (@ziw))); let ziy := (@zcZ ((@zgd) :) (@zgk));
            let ziz := (@zbz (@zit) (@zbc) (@zn) (@StackProcedure.DegreeCertificate.x) (@zbB)); let ziA := (@StackProcedure.DegreeCertificate.add (@zit) (@ziw) (@zn) (@zbc) (@zbB) (@StackProcedure.DegreeCertificate.add (@ziv) (@zE) (@zbc) (@zn) (@zbx (@ziu) (@zn) (@zbc) (@zby) (@ziz)) (@zbB)));
            let ziB := (@zea (@zf) (@zdT) (@zi) ((@(fun (_pt_v34 : (@zdR)) => (@zk (@zfY (@zed (@_pt_v34))) (@zgc (@zef (@_pt_v34)))))) :) (@zeg (@zc) (@zf) (@zi) (@zg) (@zi) (@zfY) Nat (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zgc) (@zgf) (@zgj))); let ziC := (@zdQ (@zc));
            let ziD := (@(fun (_pt_v35 : (@ziC)) => (@zbJ (@zgc (@zec (@zc) (@_pt_v35))) (@zee (@zc) (@_pt_v35))))); let ziE := (@ze (@zf)); let ziF := (@zbL (@zf)); let ziG := (@(fun (_pt_v36 : (@zdR)) => (@zj (@zf) (@zfY (@zed (@_pt_v36))) (@zef (@_pt_v36))))); let ziH := (@zen (@ziE) (@ziC) (@ziF) ((@ziG) :));
            let ziI := (@zdS (@zc) (@zi) (@zg)); let ziJ := (@zex (@zc) (@zi) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zgc) (@zgj) (@zg)); let ziK := (@zh (@zf) (@zg) (@zi)); let ziL := (@zbS (@zf) (@zg) (@zi)); let ziM := (@zet (@zc) (@zf) (@zi) (@zg) (@zfY) (@zgf) (@zi));
            let ziN := (@zes (@ziE) (@ziC) (@zdT) (@ziK) (@ziI) ((@ziG) :) (@ziF) (@ziL) (@ziM)); let ziO := (@zea (@zbD) (@zdT) (@zbF) (@zen (@ziC) (@zbD) ((@ziD) :) (@ziH)) (@zes (@ziC) (@zbD) (@zdT) (@ziI) (@zbF) (@ziH) ((@ziD) :) (@ziJ) (@ziN))); let ziP := (@zA (@ziO)); let ziQ := (@zy (@ziP)); let ziR := (@zb (@ziQ) (@zE));
            let ziS := (@zea (@ziC) (@zdT) (@ziI) (@ziH) (@ziN)); let ziT := (@zA (@ziS)); let ziU := (@zy (@ziT)); let ziV := (@zb (@ziU) (@zE)); let ziW := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@ziC) (@zbD) (@ziI) (@zbF) ((@ziD) :) (@ziJ)); let ziX := (@zea (@ziE) (@zdT) (@ziK) ((@ziG) :) (@ziM));
            let ziY := (@zA (@ziX)); let ziZ := (@zy (@ziY)); let zja := (@zb (@ziZ) (@zE)); let zjb := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@ziE) (@ziC) (@ziK) (@ziI) (@ziF) (@ziL)); let zjc := (@zgT (@zfY) (@zgf)); let zjd := (@zcr (@zjc)); let zje := (@zcs (@zfX) (@zge));
            let zjf := (@_root_.List.nil.{0} (@«α»)); let zjg := (@(fun (_pt_v37 : Unit) => (@zjf))); let zjh := (@zM (@zc)); let zji := (@zhq (@zc) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@zg) (@zjf)); let zjj := (@zX (@zc) (@«ea») (@zg));
            let zjk := (@zhl (@zc) (@zhf) (@zg) (@zhm (@zc) ((@zjg) :) (@zjh)) (@zhp (@zc) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@zhe) (@zg) ((@zjg) :) (@zjh) (@zji) (@zjj))); let zjl := (@zhw (@zc) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@zg) ((@zjg) :));
            let zjm := (@zjl (@zhy (@zc) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@zg) ((@zjg) :) (@zji))); let zjn := (@zhA (@zc) (@zhe) (@zg) (@zjh)); let zjo := (@zjn (@zhC (@zc) (@zhe) (@zg) (@zjh) (@zjj))); let zjp := (@zjl (@zji)); let zjq := (@zfz (@zjp)); let zjr := (@zcP (@zcQ (@zg (@zjf))) (@zD));
            let zjs := (@zjn (@zjj)); let zjt := (@zfz (@zjs)); let zju := (@ze (@«α»)); let zjv := (@zh (@«α») (@zg) (@«ea»)); let zjw := (@_root_.Prod.swap.{0, 0} (@«α»)); let zjx := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.swap (@«α»)); let zjy := (@zhA (@zju) (@zhe) (@zjv) (@zjw (@zc)) (@zjx (@zc) (@«ea») (@zg)));
            let zjz := (@zA (@zjy)); let zjA := (@zy (@zjz)); let zjB := (@zb (@zjA) (@zE)); let zjC := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zju) (@zc) (@zjv) (@zg) (@zT (@«α»)) (@zdz (@«α») (@zg) (@«ea»))); let zjD := (@zbz (@zjy) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zcH));
            let zjE := (@StackProcedure.DegreeCertificate.add (@zcq (@zjd)) (@zcw) (@zbc) (@zn) (@zbr (@zjd) (@zbc) (@zbc) (@zbu) (@zcx (@zjc) (@zn) (@zbc) (@zbv) (@zgY (@zG (@zje) (@zgV)) (@zbc) (@zbc) (@zhb) (@StackProcedure.DegreeCertificate.comp (@zje) (@zgV) (@zbc) (@zbc) (@zhk (@zG (@zjk) (@zhh)) (@zbc) (@zbc) (@zhv) (@StackProcedure.DegreeCertificate.comp (@zjk) (@zhh) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zb (@zjm) (@zjo)) (@zdp) (@zbc) (@zn) (@StackProcedure.DegreeCertificate.add (@zjm) (@zjo) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zfw (@zjq)) (@zx) (@zbc) (@zn) (@zfC (@zjq) (@zbc) (@zbc) (@zfD) (@zfE (@zjp) (@zn) (@zbc) (@zfF) (@zcO (@zv (@zjr)) (@zbc) (@zn) (@zcS) (@StackProcedure.DegreeCertificate.c (@zjr))))) (@zby)) (@StackProcedure.DegreeCertificate.add (@zfw (@zjt)) (@zx) (@zbc) (@zn) (@zfC (@zjt) (@zbc) (@zbc) (@zfD) (@zfE (@zjs) (@zn) (@zbc) (@zfF) (@StackProcedure.DegreeCertificate.add (@zb (@zjy) (@zjB)) (@zG (@zjC) (@zjz)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zjy) (@zjB) (@zbc) (@zbc) (@zcH) (@StackProcedure.DegreeCertificate.add (@zjA) (@zE) (@zbc) (@zn) (@zbx (@zjz) (@zn) (@zbc) (@zby) (@zjD)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zjC) (@zjz) (@zbc) (@zbc) (@zfa) (@zjD))))) (@zby))) (@zcy)) (@zhu))) (@zha))))) (@zcz));
            let zjF := (@zbz (@ziX) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zjE));
            let zjG := (@StackProcedure.DegreeCertificate.add (@zb (@ziX) (@zja)) (@zG (@zjb) (@ziY)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@ziX) (@zja) (@zbc) (@zbc) (@zjE) (@StackProcedure.DegreeCertificate.add (@ziZ) (@zE) (@zbc) (@zn) (@zbx (@ziY) (@zn) (@zbc) (@zby) (@zjF)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zjb) (@ziY) (@zbc) (@zbc) (@zcH) (@zjF)));
            let zjH := (@zbz (@ziS) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zjG)); let zjI := (@zJ (@zgc) (@zgj)); let zjJ := (@zcr (@zjI)); let zjK := (@zH (@zL) (@zi) (@zW) ((@zgb) :) (@zgi)); let zjL := (@zA (@zjK)); let zjM := (@zy (@zjL)); let zjN := (@zb (@zjM) (@zE));
            let zjO := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zL)); let zjP := (@zjO Nat (@zW) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode)); let zjQ := (@zjP (@zO) (@zZ));
            let zjR := (@zea (@zL) (@zdT) (@zW) ((@(fun (_pt_v38 : (@zdR)) => (@zQ (@zga (@zed (@_pt_v38))) (@zS (@zef (@_pt_v38)))))) :) (@zeg (@«α») (@zf) (@zi) (@«ea») (@zi) (@zga) Nat (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zS) (@zgh) (@zdI))); let zjS := (@zbC (@«α»));
            let zjT := (@zbE (@«α») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@«ea»)); let zjU := (@zdQ (@«α»)); let zjV := (@(fun (_pt_v39 : (@zjU)) => (@zbI (@«α») (@zS (@zec (@«α») (@_pt_v39))) (@zee (@«α») (@_pt_v39))))); let zjW := (@zK (@zf)); let zjX := (@zjw (@zf));
            let zjY := (@(fun (_pt_v40 : (@zdR)) => (@zP (@zf) (@zga (@zed (@_pt_v40))) (@zef (@_pt_v40))))); let zjZ := (@zen (@zjW) (@zjU) (@zjX) ((@zjY) :)); let zka := (@zdS (@«α») (@zi) (@«ea»)); let zkb := (@zex (@«α») (@zi) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zS) (@zdI) (@«ea»));
            let zkc := (@zV (@zf) (@«ea») (@zi)); let zkd := (@zjx (@zf) (@«ea») (@zi)); let zke := (@zet (@«α») (@zf) (@zi) (@«ea») (@zga) (@zgh) (@zi)); let zkf := (@zes (@zjW) (@zjU) (@zdT) (@zkc) (@zka) ((@zjY) :) (@zjX) (@zkd) (@zke));
            let zkg := (@zea (@zjS) (@zdT) (@zjT) (@zen (@zjU) (@zjS) ((@zjV) :) (@zjZ)) (@zes (@zjU) (@zjS) (@zdT) (@zka) (@zjT) (@zjZ) ((@zjV) :) (@zkb) (@zkf))); let zkh := (@zA (@zkg)); let zki := (@zy (@zkh)); let zkj := (@zb (@zki) (@zE)); let zkk := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zjS));
            let zkl := (@zkk (@zL) (@zjT) (@zW) (@zcb (@«α»)) (@zcc (@«α») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@«ea»))); let zkm := (@zea (@zjU) (@zdT) (@zka) (@zjZ) (@zkf)); let zkn := (@zA (@zkm)); let zko := (@zy (@zkn)); let zkp := (@zb (@zko) (@zE));
            let zkq := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zjU) (@zjS) (@zka) (@zjT) ((@zjV) :) (@zkb)); let zkr := (@zea (@zjW) (@zdT) (@zkc) ((@zjY) :) (@zke)); let zks := (@zA (@zkr)); let zkt := (@zy (@zks)); let zku := (@zb (@zkt) (@zE));
            let zkv := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound (@zjW) (@zjU) (@zkc) (@zka) (@zjX) (@zkd)); let zkw := (@zH (@«α») (@zi) (@«ea») (@zga) (@zgh)); let zkx := (@zcr (@zkw)); let zky := (@zd (@«α») (@zg) (@«ea») ((@zfZ) :) (@zgg)); let zkz := (@(fun (_pt_v41 : Unit) => (@«d»)));
            let zkA := (@_root_.Prod.fst.{0, 0} (@«α») (@zc)); let zkB := (@zhq (@«α») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@«ea») (@«d»)); let zkC := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.first (@«α») (@zc) (@«ea») (@zg));
            let zkD := (@zhl (@«α») (@zhf) (@«ea») (@zhm (@«α») ((@zkz) :) (@zkA)) (@zhp (@«α») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@zhe) (@«ea») ((@zkz) :) (@zkA) (@zkB) (@zkC))); let zkE := (@zhw (@«α») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@«ea») ((@zkz) :));
            let zkF := (@zkE (@zhy (@«α») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.emptyCode) (@«ea») ((@zkz) :) (@zkB))); let zkG := (@zhA (@«α») (@zhe) (@«ea») (@zkA)); let zkH := (@zkG (@zhC (@«α») (@zhe) (@«ea») (@zkA) (@zkC))); let zkI := (@zkE (@zkB)); let zkJ := (@zfz (@zkI)); let zkK := (@zcP (@zcQ (@«ea» (@«d»))) (@zD));
            let zkL := (@zkG (@zkC)); let zkM := (@zfz (@zkL));
            let zkN := (@StackProcedure.DegreeCertificate.add (@zcq (@zkx)) (@zcw) (@zbc) (@zn) (@zbr (@zkx) (@zbc) (@zbc) (@zbu) (@zcx (@zkw) (@zn) (@zbc) (@zbv) (@zgY (@zG (@zky) (@zgV)) (@zbc) (@zbc) (@zhb) (@StackProcedure.DegreeCertificate.comp (@zky) (@zgV) (@zbc) (@zbc) (@zhk (@zG (@zkD) (@zhh)) (@zbc) (@zbc) (@zhv) (@StackProcedure.DegreeCertificate.comp (@zkD) (@zhh) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zb (@zkF) (@zkH)) (@zdp) (@zbc) (@zn) (@StackProcedure.DegreeCertificate.add (@zkF) (@zkH) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zfw (@zkJ)) (@zx) (@zbc) (@zn) (@zfC (@zkJ) (@zbc) (@zbc) (@zfD) (@zfE (@zkI) (@zn) (@zbc) (@zfF) (@zcO (@zv (@zkK)) (@zbc) (@zn) (@zcS) (@StackProcedure.DegreeCertificate.c (@zkK))))) (@zby)) (@StackProcedure.DegreeCertificate.add (@zfw (@zkM)) (@zx) (@zbc) (@zn) (@zfC (@zkM) (@zbc) (@zbc) (@zfD) (@zfE (@zkL) (@zn) (@zbc) (@zfF) (@zfa))) (@zby))) (@zcy)) (@zhu))) (@zha))))) (@zcz));
            let zkO := (@zbz (@zkr) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zkN));
            let zkP := (@StackProcedure.DegreeCertificate.add (@zb (@zkr) (@zku)) (@zG (@zkv) (@zks)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zkr) (@zku) (@zbc) (@zbc) (@zkN) (@StackProcedure.DegreeCertificate.add (@zkt) (@zE) (@zbc) (@zn) (@zbx (@zks) (@zn) (@zbc) (@zby) (@zkO)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zkv) (@zks) (@zbc) (@zbc) (@zcH) (@zkO)));
            let zkQ := (@zbz (@zkm) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zkP)); let zkR := (@zcr (@zdJ)); let zkS := (@zH (@zbD) (@zi) (@zbF) (@zbL Nat) (@zbS Nat (@zg) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode))); let zkT := (@zA (@zkS)); let zkU := (@zy (@zkT)); let zkV := (@zb (@zkU) (@zE));
            let zkW := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.first Nat); let zkX := (@zca Nat (@zbF) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zdd (@zc)) (@zkW (@zc) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zg)));
            let zkY := (@zbz (@zkS) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zcH));
            let zkZ := (@StackProcedure.DegreeCertificate.add (@zb (@zkS) (@zkV)) (@zG (@zkX) (@zkT)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zkS) (@zkV) (@zbc) (@zbc) (@zcH) (@StackProcedure.DegreeCertificate.add (@zkU) (@zE) (@zbc) (@zn) (@zbx (@zkT) (@zn) (@zbc) (@zby) (@zkY)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zkX) (@zkT) (@zbc) (@zbc) (@zfa) (@zkY)));
            let zla := (@StackProcedure.DegreeCertificate.add (@zb (@zkm) (@zkp)) (@zG (@zkq) (@zkn)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zkm) (@zkp) (@zbc) (@zbc) (@zkP) (@StackProcedure.DegreeCertificate.add (@zko) (@zE) (@zbc) (@zn) (@zbx (@zkn) (@zn) (@zbc) (@zby) (@zkQ)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zkq) (@zkn) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zcq (@zkR)) (@zcw) (@zbc) (@zn) (@zbr (@zkR) (@zbc) (@zbc) (@zbu) (@zcx (@zdJ) (@zn) (@zbc) (@zbv) (@zkZ))) (@zcz)) (@zkQ)));
            let zlb := (@zbz (@zkg) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zla));
            let zlc := (@zdZ (@zG (@zjR) (@zdW)) (@zbc) (@zbc) (@zej) (@StackProcedure.DegreeCertificate.comp (@zjR) (@zdW) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zb (@zkg) (@zkj)) (@zG (@zkl) (@zkh)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zkg) (@zkj) (@zbc) (@zbc) (@zla) (@StackProcedure.DegreeCertificate.add (@zki) (@zE) (@zbc) (@zn) (@zbx (@zkh) (@zn) (@zbc) (@zby) (@zlb)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zkl) (@zkh) (@zbc) (@zbc) (@zcH) (@zlb))) (@zei)));
            let zld := (@zbz (@zjK) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zlc)); let zle := (@zjP (@zN) (@zY)); let zlf := (@zA (@zle)); let zlg := (@zy (@zlf)); let zlh := (@zb (@zlg) (@zE));
            let zli := (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.bound Nat Nat (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@_root_.Nat.succ) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.Procedure.unarySuccessor));
            let zlj := (@zjO (@zjS) (@zW) (@zjT) (@zjw Nat) (@zjx Nat (@«ea») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode))); let zlk := (@zA (@zlj)); let zll := (@zy (@zlk)); let zlm := (@zb (@zll) (@zE));
            let zln := (@zkk Nat (@zjT) (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@zdd (@«α»)) (@zkW (@«α») (@_root_.OAI.ExactQuantumFactoring.BitStackProgram.unaryCode) (@«ea»))); let zlo := (@zbz (@zlj) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zcH));
            let zlp := (@StackProcedure.DegreeCertificate.add (@zb (@zlj) (@zlm)) (@zG (@zln) (@zlk)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zlj) (@zlm) (@zbc) (@zbc) (@zcH) (@StackProcedure.DegreeCertificate.add (@zll) (@zE) (@zbc) (@zn) (@zbx (@zlk) (@zn) (@zbc) (@zby) (@zlo)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zln) (@zlk) (@zbc) (@zbc) (@zfa) (@zlo)));
            let zlq := (@zbz (@zle) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zlp));
            let zlr := (@StackProcedure.DegreeCertificate.add (@zb (@ziS) (@ziV)) (@zG (@ziW) (@ziT)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@ziS) (@ziV) (@zbc) (@zbc) (@zjG) (@StackProcedure.DegreeCertificate.add (@ziU) (@zE) (@zbc) (@zn) (@zbx (@ziT) (@zn) (@zbc) (@zby) (@zjH)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@ziW) (@ziT) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zcq (@zjJ)) (@zcw) (@zbc) (@zn) (@zbr (@zjJ) (@zbc) (@zbc) (@zbu) (@zcx (@zjI) (@zn) (@zbc) (@zbv) (@StackProcedure.DegreeCertificate.add (@zb (@zjK) (@zjN)) (@zG (@zjQ) (@zjL)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zjK) (@zjN) (@zbc) (@zbc) (@zlc) (@StackProcedure.DegreeCertificate.add (@zjM) (@zE) (@zbc) (@zn) (@zbx (@zjL) (@zn) (@zbc) (@zby) (@zld)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zjQ) (@zjL) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zb (@zle) (@zlh)) (@zG (@zli) (@zlf)) (@zbc) (@zn) (@StackProcedure.DegreeCertificate.add (@zle) (@zlh) (@zbc) (@zbc) (@zlp) (@StackProcedure.DegreeCertificate.add (@zlg) (@zE) (@zbc) (@zn) (@zbx (@zlf) (@zn) (@zbc) (@zby) (@zlq)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zli) (@zlf) (@zn) (@zbc) (@zcy) (@zlq))) (@zld))))) (@zcz)) (@zjH)));
            let zls := (@zbz (@ziO) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@zlr)); let zlt := (@zip (@zig)); let zlu := (@zfz (@zlt));
            let zlv := (@StackProcedure.DegreeCertificate.add (@zb (@zdK) (@zdN)) (@zG (@zdP) (@zdL)) (@zbc) (@zD) (@StackProcedure.DegreeCertificate.add (@zdK) (@zdN) (@zbc) (@zbc) (@zfm) (@StackProcedure.DegreeCertificate.add (@zdM) (@zE) (@zbc) (@zn) (@zbx (@zdL) (@zn) (@zbc) (@zby) (@zfn)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zdP) (@zdL) (@zD) (@zbc) (@StackProcedure.DegreeCertificate.add (@zb (@zfo) (@zft)) (@zv (@zfu)) (@zD) (@zn) (@StackProcedure.DegreeCertificate.add (@zfo) (@zft) (@zbc) (@zD) (@StackProcedure.DegreeCertificate.mul (@zcw) (@zz) (@zn) (@zbc) (@zcz) (@StackProcedure.DegreeCertificate.x)) (@StackProcedure.DegreeCertificate.mul (@zz) (@zfs) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.x) (@StackProcedure.DegreeCertificate.add (@zfr) (@zdp) (@zbc) (@zn) (@StackProcedure.DegreeCertificate.comp (@zfq) (@zdr) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zfw (@zfB)) (@zx) (@zbc) (@zn) (@zfC (@zfB) (@zbc) (@zbc) (@zfD) (@zfE (@zfA) (@zn) (@zbc) (@zfF) (@StackProcedure.DegreeCertificate.add (@zb (@zfN) (@zfQ)) (@zG (@zgl) (@zfO)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zfN) (@zfQ) (@zbc) (@zbc) (@zhQ) (@StackProcedure.DegreeCertificate.add (@zfP) (@zE) (@zbc) (@zn) (@zbx (@zfO) (@zn) (@zbc) (@zby) (@zhR)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zgl) (@zfO) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zb (@zhV) (@zhY)) (@zG (@zih) (@zhW)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zhV) (@zhY) (@zn) (@zbc) (@zbB) (@StackProcedure.DegreeCertificate.add (@zhX) (@zE) (@zbc) (@zn) (@zbx (@zhW) (@zn) (@zbc) (@zby) (@zik)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zih) (@zhW) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zb (@zio) (@ziq)) (@zdp) (@zbc) (@zn) (@StackProcedure.DegreeCertificate.add (@zio) (@ziq) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zfw (@zis)) (@zx) (@zbc) (@zn) (@zfC (@zis) (@zbc) (@zbc) (@zfD) (@zfE (@zir) (@zn) (@zbc) (@zfF) (@zix (@zG (@ziy) (@ziu)) (@zbc) (@zbc) (@ziA) (@StackProcedure.DegreeCertificate.comp (@ziy) (@ziu) (@zbc) (@zbc) (@zdZ (@zG (@ziB) (@zdW)) (@zbc) (@zbc) (@zej) (@StackProcedure.DegreeCertificate.comp (@ziB) (@zdW) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@zb (@ziO) (@ziR)) (@zce (@ziP)) (@zbc) (@zbc) (@StackProcedure.DegreeCertificate.add (@ziO) (@ziR) (@zbc) (@zbc) (@zlr) (@StackProcedure.DegreeCertificate.add (@ziQ) (@zE) (@zbc) (@zn) (@zbx (@ziP) (@zn) (@zbc) (@zby) (@zls)) (@zbB))) (@zcV (@ziP) (@zbc) (@zbc) (@zcH) (@zls))) (@zei))) (@ziz))))) (@zby)) (@StackProcedure.DegreeCertificate.add (@zfw (@zlu)) (@zx) (@zbc) (@zn) (@zfC (@zlu) (@zbc) (@zbc) (@zfD) (@zfE (@zlt) (@zn) (@zbc) (@zfF) (@zix (@zG (@zfh) (@ziu)) (@zbc) (@zn) (@ziA) (@StackProcedure.DegreeCertificate.comp (@zfh) (@ziu) (@zn) (@zbc) (@zcy) (@ziz))))) (@zby))) (@zcy)) (@zik))) (@zhR))))) (@zby)) (@StackProcedure.DegreeCertificate.add (@zdq) (@zz) (@zbc) (@zbc) (@zfc) (@StackProcedure.DegreeCertificate.x))) (@zcy)))) (@StackProcedure.DegreeCertificate.c (@zfu))) (@zfn)));
            let zlw := (@zbz (@zdE) (@zbc) (@zD) (@StackProcedure.DegreeCertificate.x) (@zlv));
            (@StackProcedure.DegreeCertificate.add (@zb (@zr) (@zF)) (@zG (@zbb) (@zB)) (@zbc) (@zD) (@StackProcedure.DegreeCertificate.add (@zr) (@zF) (@zbc) (@zbc) (@zcW) (@StackProcedure.DegreeCertificate.add (@zC) (@zE) (@zbc) (@zn) (@zbx (@zB) (@zn) (@zbc) (@zby) (@zcX)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zbb) (@zB) (@zD) (@zbc) (@StackProcedure.DegreeCertificate.add (@zb (@zdE) (@zdH)) (@zG (@zdJ) (@zdF)) (@zD) (@zD) (@StackProcedure.DegreeCertificate.add (@zdE) (@zdH) (@zD) (@zD) (@zlv) (@StackProcedure.DegreeCertificate.add (@zdG) (@zE) (@zD) (@zn) (@zbx (@zdF) (@zn) (@zD) (@zby) (@zlw)) (@zbB))) (@StackProcedure.DegreeCertificate.comp (@zdJ) (@zdF) (@zbc) (@zD) (@zkZ) (@zlw))) (@zcX)))))))

end StackProcedure

end BorderVNP
end Computability

namespace ExactQuantumFactoring.BitStackProgram.Procedure

export OAI.Computability.BorderVNP.StackProcedure (
  cost_unaryToBits
  cost_listReverse
  cost_listUnaryLength)

end ExactQuantumFactoring.BitStackProgram.Procedure
end OAI

end


