-- Prove2me | Definitions.hex_0a.hex_db.Def_DynApproxIdx_Main_NativeFringePassLoop
-- name    : DynApproxIdx_Main_NativeFringePassLoop
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:49:06.350783+00:00
-- url     : https://prove2.me/theorems/0adb8c44-01a1-5864-9235-483dcc558ee2
-- title:
--   Bounded word-RAM loop over a substring pass directory
-- statement:
--   For a valid schedule of prepared passes, a single while loop advances through all entries and produces the indexed substring view. Its cost is one plus the sum of step bounds and guard tests. The final fringe contains at most the initial fringe length plus two per pass, and its tokens equal recompression of the original substring.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Substring views maintained through a shared persistent recompression directory.

import Definitions.hex_1a.hex_50.Def_DynApproxIdx_Main_NativeFringeDirectoryWalk

namespace DynApproxIdx.Main.NativeFringePassLoop
open NativeFringeDirectoryWalk NativeFringeLayerController SubstringFringeView NativeFragmentEndpoint IndexedFragmentKeys RangeTree.RAM

abbrev Level := NativeFringeDirectory.Row × Layer

def passes (levels : List Level) := levels.map fun (_, j) => j.step
def rows (levels : List Level) := levels.map fun (_, j) => makeRow j.step j.word
def endView (v : View) (levels : List Level) := (walk v (passes levels) (rows levels)).1

def elapsed (levels : List Level) :=
  1+(levels.map (fun (_, j)=>1+Charge j)).sum

def Ready (R : ℕ) (C : Context) (p : ℕ) (v : View) (w : List ParseSymbol) (s : NatState) : List Level → Prop
  | [] => p=C.stop ∧ Header C p v s
  | (a,j)::levels => j.view=v ∧ j.word=w ∧ Entry R C p a j s ∧
      ∀d,Transition R C p a j s d → Ready R C (p+8) j.next (j.step.apply j.word) d levels

def History (R : ℕ) (C : Context) (p : ℕ) (s d : NatState) : List Level → Prop
  | [] => d=s
  | (a,j)::levels => ∃ u,Transition R C p a j s u ∧ History R C (p+8) u d levels

def Spec := (∀ (R : ℕ) (C : Context) (p : ℕ) (v : View) (w : List ParseSymbol) (s : NatState) (levels : List Level),
    128 ≤ C.header → C.header+13<R → C.stop<R → Ready R C p v w s levels →
    ∃ (cost : ℕ) (d : NatState),cost≤elapsed levels ∧ BEval R program s cost d ∧
      Header C C.stop (endView v levels) d ∧ History R C p s d levels ∧
      (endView v levels).tokens ((passes levels).foldl (fun x step=>step.apply x) w)=
        (passes levels).foldl (fun x step=>step.apply x) (v.tokens w) ∧
      (endView v levels).fringe ≤ v.fringe+2*levels.length ∧ d.input=s.input ∧ d.output=s.output) ∧ program.room
end DynApproxIdx.Main.NativeFringePassLoop


