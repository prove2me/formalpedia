-- Prove2me | Definitions.hex_4c.hex_d8.Def_DynApproxIdx_Main_NumericParsePass
-- name    : DynApproxIdx_Main_NumericParsePass
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:21:41.287161+00:00
-- url     : https://prove2.me/theorems/4cd8f415-0474-5895-8b0d-59620533fdf6
-- title:
--   Integer run and pair passes over an interned signature dictionary
-- statement:
--   Run and half compression operate on integer handles and fixed-arity interning keys. They compute precisely the canonical symbolic run or half level. Previously assigned names stay valid, every new identifier denotes exactly one symbolic tree, and at most one new name per input token is needed.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, bounded-word naming for recompression signatures.

import Definitions.hex_c0.hex_cb.Def_DynApproxIdx_Main_OrderedNameTable
import Definitions.hex_35.hex_93.Def_DynApproxIdx_Main_FragmentCover
namespace DynApproxIdx.Main.NumericParsePass
open OrderedNameTable MeasuredSequence
def decode (names : List ParseSymbol) : Key → Option ParseSymbol
  | .letter x => some (.letter x)
  | .power i n => (names[i]?).map (fun c => .power c n)
  | .pair i j => do return .pair (←names[i]?) (←names[j]?)
def models (t : Table) (names : List ParseSymbol) :=
  valid t ∧ names.Nodup ∧ names.length=count t ∧
  ∀ e∈flatten t, ∃ s, names[e.2]?=some s ∧ decode names e.1=some s
def spells (names : List ParseSymbol) (ids : List ℕ) (s : List ParseSymbol) :=
  List.Forall₂ (fun i a => names[i]?=some a) ids s

/-- Nodes already present at the next level can reuse a handle directly. -/
inductive Item where | keep (id : ℕ) | make (key : Key)
def target (names : List ParseSymbol) : Item → Option ParseSymbol
  | .keep i => names[i]?
  | .make k => decode names k
def put (t : Table) : Item → ℕ × Table
  | .keep i => (i,t)
  | .make k => intern t k
def pack (t : Table) : List Item → List ℕ × Table
  | [] => ([],t)
  | x::xs => let a:=put t x;let z:=pack a.2 xs;(a.1::z.1,z.2)

def rows : List ℕ → List (ℕ × ℕ)
  | [] => []
  | x::xs => match rows xs with
    | [] => [(x,1)]
    | (y,n)::ys => if x=y then (x,n+1)::ys else (x,1)::(y,n)::ys
def runItems (ids : List ℕ) := (rows ids).map fun x => Item.make (.power x.1 x.2)
def halfItems (side : ℕ → Bool) : List ℕ → List Item
  | [] => []
  | [x] => [.keep x]
  | x::y::xs => if side x && !side y then .make (.pair x y)::halfItems side xs
                 else .keep x::halfItems side (y::xs)
end DynApproxIdx.Main.NumericParsePass


