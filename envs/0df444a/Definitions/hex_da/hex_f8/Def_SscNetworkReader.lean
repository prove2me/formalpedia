-- Prove2me | Definitions.hex_da.hex_f8.Def_SscNetworkReader
-- name    : SscNetworkReader
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:20.795298+00:00
-- url     : https://prove2.me/theorems/daf81cd9-6a1e-5f39-8014-02acb817bd64
-- title:
--   Streaming readers for ordered port networks and Boolean circuits
-- statement:
--   Reads the six unary dimensions, ordered vertex data, finite indices, requested vertex and incident bits. Decodes Boolean circuit descriptions and evaluates the selected entry on the encoded query.

import Definitions.hex_2b.hex_2b.Def_SscBooleanLift

namespace Ssc.D1.Reader

abbrev Read (α : Type) := List Ssc.Symbol → Option (α × List Ssc.Symbol)

def unary : Read ℕ
  | .sep :: rest => some (0,rest)
  | .one :: rest => (unary rest).map (fun (n,tail) => (n+1,tail))
  | _ => none

def bit : Read Bool
  | .zero :: rest => some (false,rest)
  | .one :: rest => some (true,rest)
  | _ => none

def many {α : Type} (read : Read α) : ℕ → Read (List α)
  | 0, rest => some ([],rest)
  | n+1, rest => do
    let (x,tail) ← read rest
    let (xs,tail) ← many read n tail
    return (x::xs,tail)

def index (bound : ℕ) : Read (Fin bound) := fun word => do
  let (i,rest) ← unary word
  if hi : i < bound then some (⟨i,hi⟩,rest) else none

structure Row (e : ℕ) where
  ports : List (Fin e)
  description : List Bool
  deriving Inhabited

def row (e : ℕ) : Read (Row e) := fun word => do
  let (degree,tail) ← unary word
  let (ports,tail) ← many (index e) degree tail
  let (size,tail) ← unary tail
  let (description,tail) ← many bit size tail
  return (⟨ports,description⟩,tail)

def rowAt {e n : ℕ} (rows : List (Row e)) (i : Fin n) : Row e := rows[i.val]?.getD default

/-- Read the six unary dimensions, followed by both ordered tables of vertex rows. -/
def network : Read Input := fun word => do
  let (s,rest) ← unary word
  let (prec,rest) ← unary rest
  let (ell,rest) ← unary rest
  let (l,rest) ← unary rest
  let (r,rest) ← unary rest
  let (e,rest) ← unary rest
  let (left,rest) ← many (row e) l rest
  let (right,rest) ← many (row e) r rest
  return (⟨s,prec,ell,l,r,e,fun i => (rowAt left i).ports, fun i => (rowAt right i).ports,
    fun i => (rowAt left i).description, fun i => (rowAt right i).description⟩,rest)

def vertexTag (I : Input) : Read (Vertex I) := fun word => do
  let (right,rest) ← bit word
  if right then
    let (i,rest) ← index I.right rest
    return (.inr i,rest)
  else
    let (i,rest) ← index I.left rest
    return (.inl i,rest)

structure Call where
  precision : ℕ
  description : List Bool
  args : List Bool
  deriving Repr, DecidableEq

def call : Read Call := fun word => do
  let (I,rest) ← network word
  let (v,rest) ← vertexTag I rest
  let (args,rest) ← many bit (ports I v).length rest
  return (⟨I.prec,Sum.elim I.leftDescription I.rightDescription v,args⟩,rest)

def readSymbols : List Bool → Option (List Ssc.Symbol)
  | [] => some []
  | x::y::rest => (readSymbols rest).map (fun tail =>
    (match x,y with
     | false,false => .blank
     | false,true => .zero
     | true,false => .one
     | true,true => .sep)::tail)
  | [_] => none

def gate : Read Ssc.Gate
  | .zero :: .zero :: rest => (bit rest).map (fun (b,t) => (.lit b,t))
  | .zero :: .one :: rest => (unary rest).map (fun (i,t) => (.neg i,t))
  | .one :: b :: rest => do
    let (i,t) ← unary rest
    let (j,t) ← unary t
    match b with
    | .zero => return (.conj i j,t)
    | .one => return (.disj i j,t)
    | _ => none
  | _ => none

def entry : Read Ssc.Entry
  | .zero :: rest => some (.equal,rest)
  | .one :: rest => do
    let (n,t) ← unary rest
    let (program,t) ← many gate n t
    return (.gates program,t)
  | _ => none

/-- Evaluate a circuit or equality predicate directly on an encoded vertex query. -/
def booleanVertex (word : List Ssc.Symbol) : Option (List Bool) := do
  let (request,[]) ← call word | none
  let encoded ← readSymbols request.description
  let (op,[]) ← entry encoded | none
  let z : ℕ := if op.eval request.args then 1 else 0
  return (List.finRange request.precision).map (fun b => z.testBit b.val)

end Ssc.D1.Reader

namespace Ssc.PortReadFacts

open Ssc Ssc.D1

theorem unaryRead (n : ℕ) (tail : List Symbol) :
    Reader.unary (unary n++tail)=some (n,tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [unary,List.replicate_succ,Reader.unary] at ih ⊢
    exact ih

theorem bitRead (b : Bool) (tail : List Symbol) : Reader.bit (Ssc.bit b::tail)=some (b,tail) := by cases b <;> rfl

theorem manyRead {α β : Type} (rd : Reader.Read α) (enc : β→List Symbol) (out : β→α)
    (ok : ∀ b tail, rd (enc b++tail)=some (out b,tail))
    (xs : List β) (rest : List Symbol) :
    Reader.many rd xs.length (xs.flatMap enc++rest)=some (xs.map out,rest) := by
  induction xs generalizing rest with
  | nil => rfl
  | cons x xs ih =>
    simp [Reader.many,List.append_assoc,ok,ih]

theorem readBits (bs : List Bool) (tail : List Symbol) :
    Reader.many Reader.bit bs.length (bs.map Ssc.bit++tail)=some (bs,tail) := by
  induction bs generalizing tail with
  | nil => rfl
  | cons b bs ih => simp [Reader.many,bitRead,ih]

theorem indexRead {e : ℕ} (i : Fin e) (tail : List Symbol) :
    Reader.index e (unary i.val++tail)=some (i,tail) := by simp [Reader.index,unaryRead,i.isLt]

end Ssc.PortReadFacts


