-- Prove2me | Definitions.hex_ff.hex_5f.Def_DynApproxIdx_Main_FrozenAnchorCoordinates
-- name    : DynApproxIdx_Main_FrozenAnchorCoordinates
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:32:31.968574+00:00
-- url     : https://prove2.me/theorems/ff5ff4c5-e4a4-5f97-8606-fd5b111e7519
-- title:
--   Stable positions for frozen dictionary IDs under dynamic edits
-- statement:
--   Represent sorted text positions by successive gaps in a balanced 2–3 tree, resolving a frozen identifier by its persistent positional rank.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_b7.hex_a3.Def_DynApproxIdx_Main_MeasuredSequence

namespace DynApproxIdx.Main.FrozenAnchorCoordinates
open MeasuredSequence

/-- A frozen dictionary ID is its rank in the initial positional ordering.
The gap is the distance from the preceding ID; inactive IDs remain as ghosts. -/
structure Gap where
  delta : ℕ
  alive : Bool
  deriving Inhabited, DecidableEq

abbrev Node := Tree Gap (ℕ×ℕ)
abbrev Store := Seq Gap (ℕ×ℕ)

def operations : Ops Gap (ℕ×ℕ) :=
  ⟨fun g=>(g.delta,if g.alive then 1 else 0),fun a b=>(a.1+b.1,a.2+b.2)⟩

def observed (off : ℕ) : List Gap → List (ℕ×Bool)
  | [] => []
  | g::gs => (off+g.delta,g.alive)::observed (off+g.delta) gs

def mass (gs : List Gap) := (gs.map Gap.delta).sum

def translate (insert : Bool) (pivot x : ℕ) :=
  if pivot<x then (if insert then x+1 else x-1) else x

def shiftGap (insert : Bool) (g : Gap) : Gap := ⟨if insert then g.delta+1 else g.delta-1,g.alive⟩

/-- An unchanged suffix of the ordered dictionary block moves by one letter
when a text edit precedes it. Exactly one crossing gap can change. -/
def shiftTree (insert : Bool) (pivot : ℕ) : Node → Node×ℕ
  | .leaf g _ => (tip operations (if pivot<g.delta then shiftGap insert g else g),1)
  | .two _ _ _ a b =>
    if pivot<a.measure.1 then let z:=shiftTree insert pivot a; (pair operations z.1 b,z.2+1)
    else let z:=shiftTree insert (pivot-a.measure.1) b; (pair operations a z.1,z.2+1)
  | .three _ _ _ a b c =>
    if pivot<a.measure.1 then let z:=shiftTree insert pivot a; (triple operations z.1 b c,z.2+1)
    else if pivot<a.measure.1+b.measure.1 then let z:=shiftTree insert (pivot-a.measure.1) b; (triple operations a z.1 c,z.2+1)
    else let z:=shiftTree insert (pivot-(a.measure.1+b.measure.1)) c; (triple operations a b z.1,z.2+1)

def shift (store : Store) (insert : Bool) (pivot : ℕ) : Store×ℕ :=
  match store with
  | none => (none,0)
  | some t => let z:=shiftTree insert pivot t; (some z.1,z.2)

/-- Recover the current raw-letter position of the same immutable dictionary
identifier. The rank is fixed and need not be rewritten after text edits. -/
def readTree (off rank : ℕ) : Node → (ℕ×Bool)×ℕ
  | .leaf g _ => ((off+g.delta,g.alive),1)
  | .two _ _ _ a b =>
    let z:=if rank<a.count then readTree off rank a else readTree (off+a.measure.1) (rank-a.count) b
    (z.1,z.2+1)
  | .three _ _ _ a b c =>
    let z:=if rank<a.count then readTree off rank a
      else if rank<a.count+b.count then readTree (off+a.measure.1) (rank-a.count) b
      else readTree (off+a.measure.1+b.measure.1) (rank-(a.count+b.count)) c
    (z.1,z.2+1)

def read (store : Store) (rank : ℕ) : (ℕ×Bool)×ℕ :=
  (store.map (readTree 0 rank)).getD ((0,false),0)

def levels (store : Store) := (store.map MeasuredSequence.Tree.height).getD 0

def distances (off : ℕ) : List (ℕ×Bool) → List Gap
  | [] => []
  | (x,b)::xs => ⟨x-off,b⟩::distances x xs

def shifts (s : Store) : List (Bool×ℕ) → Store×ℕ
  | []=>(s,0)
  | (ins,p)::ops=>let t:=shift s ins p;let z:=shifts t.1 ops;(z.1,t.2+z.2)

def moved (ops : List (Bool×ℕ)) (x : ℕ) := ops.foldl (fun c op=>translate op.1 op.2 c) x

end DynApproxIdx.Main.FrozenAnchorCoordinates


