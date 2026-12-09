-- Prove2me | Definitions.hex_61.hex_55.Def_DynApproxIdx_Main_LocalParseSplice
-- name    : DynApproxIdx_Main_LocalParseSplice
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:21:16.230114+00:00
-- url     : https://prove2.me/theorems/615510b5-d6c4-5cea-9236-7e8cf7f3bff7
-- title:
--   Dynamic bottom-up parse splice and boundary fusion
-- statement:
--   A concrete procedure updates the complete balanced sequence of every parse level after any contiguous replacement. It preserves the passes and constructs the true edited parse, including the precise final parent patch. At level i either emitted replacement list has length at most its initial length plus 2i. External equal-symbol runs remain encoded as one symbol and multiplicity.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 5, propagation of a text insertion or deletion through the shared signature parse.

import Definitions.hex_32.hex_99.Def_DynApproxIdx_Main_MeasuredParseEndpoints
import Definitions.hex_c7.hex_8e.Def_DynApproxIdx_Main_ParseBoundaryJoin
namespace DynApproxIdx.Main.LocalParseSplice
open MeasuredParseEndpoints MeasuredSequence
structure Patch where
  start : ℕ
  old : Tokens
  new : Tokens
def mergeRuns (a b : List FragmentRow) := closeParseCursor (joinRunEnds a.reverse b)
/-- Expand neither external run. Its full multiplicity already fits in its row. -/
def emit (op : FragmentPass) (l r : Option FragmentRow) (s : Tokens) : Tokens :=
  match op with
  | .runs => (mergeRuns (mergeRuns l.toList (parseRuns s)) r.toList).map fun t => .power t.1 t.2
  | .half side => halfLevel side (l.toList.map Prod.fst++s++r.toList.map Prod.fst)
def lift (op : FragmentPass) (p s : Info) (before after : Tokens) : Patch :=
  let l := descriptor op true p
  let r := descriptor op false s
  ⟨p.parents-l.toList.length,emit op l r before,emit op l r after⟩
def fromList (op : FragmentPass) (s : Tokens) : Seq ParseSymbol Info :=
  s.foldr (fun x z => splice (ops op) z 0 0 (some (tip (ops op) x))) none
abbrev Layer := FragmentPass × Seq ParseSymbol Info
/-- Each layer splits the old sequence, reads the summaries of its two retained
contexts, splices the replacement there, and propagates two short parent lists. -/
def levelStep (f : FragmentPass) (t : Seq ParseSymbol Info) (p : Patch) : (Seq ParseSymbol Info) × Patch :=
  let z := divide (ops f) t p.start
  let s := (divide (ops f) z.2 p.old.length).2
  (splice (ops f) t p.start p.old.length (fromList f p.new),
    lift f (get z.1) (get s) p.old p.new)
def update : List Layer → Patch → List Layer × Patch
  | [],p => ([],p)
  | (f,t)::layers,p =>
    let step := levelStep f t p
    let out := update layers step.2
    ((f,step.1)::out.1,out.2)
def deltas : List Layer → Patch → List (ℕ × ℕ)
  | [],p => [(p.old.length,p.new.length)]
  | (f,t)::layers,p => (p.old.length,p.new.length)::deltas layers (levelStep f t p).2
def represents : List Layer → Tokens → Prop
  | [],_ => True
  | (f,t)::layers,s => Sound (ops f) t ∧ flatten t=s ∧ represents layers (f.apply s)
def applies (p : Patch) (x y : Tokens) := ∃ a b : Tokens, a.length=p.start ∧ x=a++p.old++b ∧ y=a++p.new++b
end DynApproxIdx.Main.LocalParseSplice


