-- Prove2me | Definitions.hex_6b.hex_e7.Def_SscWordProcedureOps
-- name    : SscWordProcedureOps
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:01:36.796002+00:00
-- url     : https://prove2.me/theorems/6be7548b-673d-5dbe-afca-92d551c06508
-- title:
--   Register operations for procedure calls
-- statement:
--   Implement updates, constants, word concatenation and sequential composition on the physical registers.

import Definitions.hex_96.hex_2d.Def_SscWordProcedureLoop

namespace Ssc.WordCode.WordProcedure

open Block Resources

def copyTo {v w} (d i : Fin v) : Command v w := .onVisible (assign d i) (assign_poly ..)
def clearAt {v w} (i : Fin v) : Command v w := .onVisible (clear i) (clear_poly ..)
def pushAt {v w} (i : Fin v) (b : Bool) : Command v w := .onVisible (push i b) (push_poly ..)
def tailAt {v w} (i : Fin v) : Command v w := .onVisible (Block.tail i) (tail_poly ..)
def appendTo {v w} (d i : Fin v) : Command v w := .onVisible (append d i) (append_poly ..)
def bitAt {v w} (i : Fin v) (b : Bool) : Command v w := .onVisible (storeBit i b) (bit_poly ..)
def idle {v w} : Command v w := .onVisible skip poly_skip

@[simp] theorem copyTo_eval {v w} (d i : Fin v) (s : Store v) :
    (copyTo (w:=w) d i).eval s=Function.update s d (s i) := rfl
@[simp] theorem clearAt_eval {v w} (i : Fin v) (s : Store v) :
    (clearAt (w:=w) i).eval s=Function.update s i [] := rfl
@[simp] theorem pushAt_eval {v w} (i : Fin v) (b : Bool) (s : Store v) :
    (pushAt (w:=w) i b).eval s=Function.update s i (b::s i) := rfl
@[simp] theorem tailAt_eval {v w} (i : Fin v) (s : Store v) :
    (tailAt (w:=w) i).eval s=Function.update s i (s i).tail := rfl
@[simp] theorem appendTo_eval {v w} (d i : Fin v) (s : Store v) :
    (appendTo (w:=w) d i).eval s=Function.update s d (s d++s i) := rfl
@[simp] theorem bitAt_eval {v w} (i : Fin v) (b : Bool) (s : Store v) :
    (bitAt (w:=w) i b).eval s=Function.update s i [b] := by
  funext j; by_cases eq : j=i <;> simp [bitAt,Command.onVisible,storeBit,seq,clear,push,eq,Function.update_of_ne]
@[simp] theorem idle_eval {v w} (s : Store v) : (idle (w:=w)).eval s=s := rfl
@[simp] theorem then_eval {v w} (a b : Command v w) (s : Store v) : (a.thenDo b).eval s=b.eval (a.eval s) := rfl
@[simp] theorem branch_eval {v w} (i : Fin v) (a b : Command v w) (s : Store v) :
    (branchOn i a b).eval s=(if (s i).headD false then b.eval s else a.eval s) := rfl
@[simp] theorem call_eval {v w n} (p : Operation w n) (dest : Fin v) (args : Fin n→Fin v) (s : Store v) :
    (call p dest args).eval s=Function.update s dest (p.eval (s ∘ args)) := rfl

def sequence {v w} : List (Command v w)→Command v w
  | [] => idle
  | a::as => a.thenDo (sequence as)

@[simp] theorem seq_nil {v w} (s : Store v) : (sequence (w:=w) []).eval s=s := rfl
@[simp] theorem seq_cons {v w} (a : Command v w) (as : List (Command v w)) (s : Store v) :
    (sequence (a::as)).eval s=(sequence as).eval (a.eval s) := rfl

end Ssc.WordCode.WordProcedure


