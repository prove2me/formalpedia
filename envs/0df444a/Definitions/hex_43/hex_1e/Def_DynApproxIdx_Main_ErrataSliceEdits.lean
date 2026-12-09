-- Prove2me | Definitions.hex_43.hex_1e.Def_DynApproxIdx_Main_ErrataSliceEdits
-- name    : DynApproxIdx_Main_ErrataSliceEdits
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:21:37.170321+00:00
-- url     : https://prove2.me/theorems/431e9972-53ce-5f1f-8448-79b88d707764
-- title:
--   Bounded-size slice splices at an indexed divergence
-- statement:
--   A finite edit on a slice list produces the exact dictionary copies, query corrections or single Hamming substitution used by the public search. Inserted letters use original document handles. Every output contains at most two more slices and remains valid. Dropping a prefix preserves its spelling and never increases the slice count.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5 and 8, dictionary-first and query-first transformations and Hamming substitution.

import Definitions.hex_7b.hex_71.Def_DynApproxIdx_Main_ErrataSliceLCE
import Definitions.hex_71.hex_89.Def_DynApproxIdx_Main_SubstitutionErrata
namespace DynApproxIdx.Main.ErrataSliceEdits
open ErrataSliceLCE
abbrev View := List ErrataSliceLCE.Slice

/-- Split in one traversal. A position beyond the end yields an empty remainder. -/
def cut : View → ℕ → View × View
  | [],_ => ([],[])
  | s::ss,n =>
    if n=0 then ([],s::ss)
    else if n < s.size then
      ([⟨s.doc,s.start,n⟩],⟨s.doc,s.start+n,s.size-n⟩::ss)
    else let p := cut ss (n-s.size); (s::p.1,p.2)

/-- A reference to the first actual character, skipping empty slices. -/
def first : View → Option ErrataSliceLCE.Slice
  | [] => none
  | s::ss => if s.size=0 then first ss else some ⟨s.doc,s.start,1⟩
inductive Mode where | copies | patterns | corrected

/-- Materialize slice descriptors for the three possible divergence edits, ordered
as in the corresponding public Hamming or edit routine. -/
def emit (mode : Mode) (pre post tail : View) (r w : Option ErrataSliceLCE.Slice) : List View :=
  match r, w with
  | some c, some _ =>
    let ins := pre++c::post
    let del := pre++tail
    let sub := pre++c::tail
    match mode with
    | .copies => [ins,del,sub]
    | .patterns => [del,ins,sub]
    | .corrected => [sub]
  | some c, none => match mode with | .copies => [pre++[c]] | _ => []
  | _,_ => []
def edits (mode : Mode) (d : ℕ) (ref w : View) : List View :=
  let (pre,post) := cut w d
  emit mode pre post (cut post 1).2 (first (cut ref d).2) (first post)
end DynApproxIdx.Main.ErrataSliceEdits


