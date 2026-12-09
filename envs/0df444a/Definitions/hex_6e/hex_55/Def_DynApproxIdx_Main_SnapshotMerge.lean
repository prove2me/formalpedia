-- Prove2me | Definitions.hex_6e.hex_55.Def_DynApproxIdx_Main_SnapshotMerge
-- name    : DynApproxIdx_Main_SnapshotMerge
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:26:06.804813+00:00
-- url     : https://prove2.me/theorems/6e556a8e-f1c1-5c79-bd87-05a3582143de
-- title:
--   Balanced merging of forward text-edit scans
-- statement:
--   Keep and skip records consume consecutive runs of the preceding frozen text. Emit records insert new letters. Each original edit gives at most three records. A forward merge composes two such scans, counting every recursive merge decision. Adjacent pairs are merged in balanced levels to give the new phase snapshot in a single final pass.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Constructive implementation detail for phase snapshots in Appendix A.

import Definitions.hex_8c.hex_46.Def_DynApproxIdx_Main_Index

namespace DynApproxIdx.Main

/-- A forward scan either consumes a run of old letters, optionally copying
it to the output, or emits a new letter. These records have constant size. -/
inductive TextScan where
  | use (copy : Bool) (count : ℕ)
  | emit (letter : ℕ)
  deriving DecidableEq, Repr

namespace TextScan

def consumed : List TextScan → ℕ
  | [] => 0
  | .use _ n :: fs => n+consumed fs
  | .emit _ :: fs => consumed fs

def produced : List TextScan → ℕ
  | [] => 0
  | .use true n :: fs => n+produced fs
  | .use false _ :: fs => produced fs
  | .emit _ :: fs => 1+produced fs

def run : List TextScan → List ℕ → List ℕ
  | [],_ => []
  | .emit x :: fs,T => x :: run fs T
  | .use false n :: fs,T => run fs (T.drop n)
  | .use true n :: fs,T => T.take n ++ run fs (T.drop n)

/-- Merge two forward scans without materializing any intermediate text.
A comparison removes a record from at least one of the scans. -/
def countedMerge : List TextScan → List TextScan → ℕ × List TextScan
  | _,[] => (0,[])
  | fs,.emit x::gs =>
      let (t,out) := countedMerge fs gs
      (t+1,.emit x::out)
  | [],.use _ _::gs =>
      let (t,out) := countedMerge [] gs
      (t+1,out)
  | .use false n::fs,.use b m::gs =>
      let (t,out) := countedMerge fs (.use b m::gs)
      (t+1,.use false n :: out)
  | .emit x::fs,.use _ 0::gs =>
      let (t,out) := countedMerge (.emit x::fs) gs
      (t+1,out)
  | .emit x::fs,.use b (m+1)::gs =>
      let (t,out) := countedMerge fs (.use b m::gs)
      (t+1,if b then .emit x::out else out)
  | .use true n::fs,.use b m::gs =>
      if n ≤ m then
        let (t,out) := countedMerge fs (.use b (m-n)::gs)
        (t+1,.use b n::out)
      else
        let (t,out) := countedMerge (.use true (n-m)::fs) gs
        (t+1,.use b m::out)
termination_by fs gs => fs.length+gs.length
decreasing_by all_goals simp_wf

def merge (f g : List TextScan) : List TextScan := (countedMerge f g).2

/-- A single edit is a constant-size forward scan; queries leave the text intact. -/
def ofOp (length : ℕ) : Op → List TextScan
  | .ins p x => [.use true (min p length), .emit x, .use true (length-min p length)]
  | .del p => if p < length then [.use true p,.use false 1,.use true (length-p-1)]
              else [.use true length]
  | .qry _ _ => [.use true length]

/-- Merge adjacent edit groups in parallel at each level, preserving chronological order. -/
def mergePairs : List (List TextScan) → List (List TextScan)
  | [] => []
  | [f] => [f]
  | f::g::rest => merge f g :: mergePairs rest

def volume (xs : List (List TextScan)) : ℕ := (xs.map List.length).sum

def nextLength (n : ℕ) : Op → ℕ
  | .ins _ _ => n+1
  | .del p => if p < n then n-1 else n
  | .qry _ _ => n

def editPlans : ℕ → List Op → List (List TextScan)
  | _,[] => []
  | n,o::ops => ofOp n o :: editPlans (nextLength n o) ops

def levels : ℕ → List (List TextScan) → List (List TextScan)
  | 0,fs => fs
  | d+1,fs => levels d (mergePairs fs)

def levelCost : List (List TextScan) → ℕ
  | [] => 0
  | [_] => 0
  | f::g::rest => (countedMerge f g).1 + levelCost rest

def totalCost : ℕ → List (List TextScan) → ℕ
  | 0,_ => 0
  | d+1,fs => levelCost fs + totalCost d (mergePairs fs)

/-- Reconstruct the frozen text after a log of edits, using a single final
forward scan of the preceding snapshot. Empty logs return the old text. -/
def materialize (T : List ℕ) (ops : List Op) : List ℕ :=
  match levels (Nat.clog 2 ops.length) (editPlans T.length ops) with
  | [] => T
  | f::_ => run f T

end TextScan
end DynApproxIdx.Main


