-- Prove2me | Definitions.hex_32.hex_99.Def_DynApproxIdx_Main_MeasuredParseEndpoints
-- name    : DynApproxIdx_Main_MeasuredParseEndpoints
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:37:56.645799+00:00
-- url     : https://prove2.me/theorems/329958eb-aaba-5ea1-a7cf-51a35c9168f9
-- title:
--   Compositional parse statistics and prefix/suffix queries
-- statement:
--   A parse sequence caches constant-size records for count, raw length, compressed parents and its edge runs. Two rank splits give either exact edge descriptor and the true next-level cut of a substring. The operation works on every balanced sequence state, including those created by splices, without an absolute-position table.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, dynamic maintenance of context-insensitive fragments.

import Definitions.hex_b7.hex_a3.Def_DynApproxIdx_Main_MeasuredSequence
import Definitions.hex_4c.hex_36.Def_DynApproxIdx_Main_IndexedFragmentKeys
namespace DynApproxIdx.Main.MeasuredParseEndpoints
open MeasuredSequence
abbrev Tokens := List ParseSymbol
structure Info where
  count : ℕ := 0
  raw : ℕ := 0
  parents : ℕ := 0
  first : Option ParseSymbol := none
  last : Option ParseSymbol := none
  leading : ℕ := 0
  trailing : ℕ := 0
  deriving Inhabited

def runPrefix (s : Tokens) := (s.takeWhile (fun x => decide (some x=s.head?))).length
def info (op : FragmentPass) (s : Tokens) : Info :=
  ⟨s.length,(fragmentSpelling s).length,(op.apply s).length,s.head?,s.getLast?,runPrefix s,runPrefix s.reverse⟩
def rebate (op : FragmentPass) (x y : Option ParseSymbol) :=
  match x,y with
  | some a,some b => 1-fragmentChildStep op (some a) b
  | _,_ => 0
def combine (op : FragmentPass) (a b : Info) : Info :=
  if a.count=0 then b else if b.count=0 then a else
    ⟨a.count+b.count,a.raw+b.raw,a.parents+b.parents-rebate op a.last b.first,
      a.first,b.last,
      if a.leading=a.count ∧ a.first=b.first then a.count+b.leading else a.leading,
      if b.trailing=b.count ∧ b.last=a.last then b.count+a.trailing else b.trailing⟩
def ops (op : FragmentPass) : Ops ParseSymbol Info := ⟨fun x => info op [x],combine op⟩
def get (t : Seq ParseSymbol Info) := (measured t).getD {}
def descriptor (op : FragmentPass) (rev : Bool) (x : Info) : Option FragmentRow := do
  let c ← if rev then x.last else x.first
  match op with
  | .runs => return (c,if rev then x.trailing else x.leading)
  | .half L =>
    if (if rev then decide (c∈L) else decide (c∉L)) then return (c,1) else none
/-- Each endpoint uses two tree splits and reads two constant-size summaries. -/
def left (op : FragmentPass) (t : Seq ParseSymbol Info) (i : ℕ) :=
  let z := divide (ops op) t i
  let d := descriptor op false (get z.2)
  (d,(get (divide (ops op) t (i+IndexedFragmentKeys.arity d)).1).parents)
def right (op : FragmentPass) (t : Seq ParseSymbol Info) (i : ℕ) :=
  let z := divide (ops op) t i
  let d := descriptor op true (get z.1)
  (d,(get (divide (ops op) t (i-IndexedFragmentKeys.arity d)).1).parents)
end DynApproxIdx.Main.MeasuredParseEndpoints


