-- Prove2me | Definitions.hex_ff.hex_f6.Def_DynApproxIdx_Main_LocalRunContext
-- name    : DynApproxIdx_Main_LocalRunContext
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T17:10:53.487141+00:00
-- url     : https://prove2.me/theorems/fff6398f-f3f4-511c-81f8-c18fcd723a0f
-- title:
--   Bounded local run contexts around a physical parse anchor
-- statement:
--   The two concrete, query-independent anchor strings defined by the leftmost and rightmost tokens reachable across the allowed number of true run transitions and the original raw cut immediately after the anchor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 7, Lemma 7.14, original lines 1468–1497 and 1620–1631. A local variant using neighborhoods defined by the exact number of run transitions in the selected parse layer, with the original native balanced-partition machine.

import Definitions.hex_57.hex_ef.Def_DynApproxIdx_Main_NearbyParseDefects

namespace DynApproxIdx.Main

open PMEdits.Main

/-- Transitions between the two indicated token positions in the physical layer. -/
def tokenRunChanges (s : List ParseSymbol) (l r : ℕ) : Finset ℕ :=
  (layerRunEnds s).toFinset ∩ Finset.Ico l r

/-- Full left token of the radius-bounded run neighborhood of an anchor. -/
def localRunLeft (s : List ParseSymbol) (i radius : ℕ) : ℕ :=
  let U := (Finset.Icc 0 i).filter (fun j => (tokenRunChanges s j i).card ≤ radius)
  U.min' (by exact ⟨i,Finset.mem_filter.mpr ⟨by simp,by simp [tokenRunChanges]⟩⟩)

/-- Full right token of the radius-bounded run neighborhood of an anchor. -/
def localRunRight (s : List ParseSymbol) (i radius : ℕ) : ℕ :=
  let U := (Finset.Icc i (max i (s.length-1))).filter (fun j => (tokenRunChanges s i j).card ≤ radius)
  U.max' (by exact ⟨i,Finset.mem_filter.mpr ⟨by simp,by simp [tokenRunChanges]⟩⟩)

/-- The two raw local strings split immediately after the anchor token. -/
def runAnchorWords (s : List ParseSymbol) (i radius : ℕ) : List ℕ × List ℕ :=
  let w := fragmentSpelling s
  let l := (fragmentSpelling (s.take (localRunLeft s i radius))).length
  let c := (fragmentSpelling (s.take (i+1))).length
  let r := (fragmentSpelling (s.take (localRunRight s i radius+1))).length
  (frag w l c,frag w c r)

end DynApproxIdx.Main


