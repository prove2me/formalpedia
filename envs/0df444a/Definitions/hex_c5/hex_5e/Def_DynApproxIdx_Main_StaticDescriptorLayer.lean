-- Prove2me | Definitions.hex_c5.hex_5e.Def_DynApproxIdx_Main_StaticDescriptorLayer
-- name    : DynApproxIdx_Main_StaticDescriptorLayer
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T10:36:45.015587+00:00
-- url     : https://prove2.me/theorems/c55e6ee9-6088-5dd2-a1d9-100266f9f4c7
-- title:
--   Stored-length splices and descriptor tables
-- statement:
--   Split descriptor lists at a letter offset without any corpus access. Use two such splits and the divergence walk to produce corrected descriptors. Define a sorted descriptor table for zero-budget reporting.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b.

import Definitions.hex_9c.hex_34.Def_DynApproxIdx_Main_StaticDescriptorCorrections
import Definitions.hex_4d.hex_0b.Def_DynApproxIdx_Main_StaticDescriptorSearch
set_option autoImplicit false
namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence

structure SegmentSplit where
  left : Desc
  right : Desc
  visits : ℕ

def splitStored : ℕ → Desc → SegmentSplit
  | _, [] => ⟨[], [], 0⟩
  | d, s :: D =>
    if d = 0 then ⟨[], s :: D, 1⟩ else
    if d < s.n then ⟨[Seg.cut d s], Seg.rest d s :: D, 1⟩ else
      let x := splitStored (d - s.n) D
      ⟨s :: x.left, x.right, x.visits + 1⟩

structure SpineResult where
  copies : List Desc
  cost : Cost
  visits : ℕ

def splitCopies (edit patternSide : Bool) (src : ℕ → List ℕ) (R W : Desc) : SpineResult :=
  let walk := walkC src R W
  let d := walk.val
  let read := descAt src R d
  let b := Seg.lit (read.1.getD 0)
  let x := splitStored d W
  let y := splitStored (d + 1) W
  let ins := x.left ++ [b] ++ x.right
  let del := x.left ++ y.right
  let sub := x.left ++ [b] ++ y.right
  let copies :=
    if d < Desc.total R then
      if d < Desc.total W then
        if edit then
          if patternSide then [del,ins,sub] else [ins,del,sub]
        else [sub]
      else if edit && !patternSide then [x.left ++ [b]] else []
    else []
  ⟨copies, Cost.add walk.cost read.2, x.visits + y.visits⟩

end DynApproxIdx.Main.DescLCE

namespace DynApproxIdx.Main.DescLCE
open DynApproxIdx.Main.ErrataCosts DynApproxIdx.Main.ErrataDivergence
open DynApproxIdx.Main.StaticRank (intervals)
open DynApproxIdx.Main.ErrataBuckets (Entry)
open DynApproxIdx.Main.StaticErrataOracleIndex DynApproxIdx.Main.StaticErrataOracleIndex.S2
open DynApproxIdx.Main.StaticErrataOracleIndex.S2b
open DynApproxIdx.Main.PairedStaticRectangles

def tableBuild (src : ℕ → List ℕ) (T : List (ℕ × Desc)) := sortRowsD src T

def tableEmit (src : ℕ → List ℕ) (p : Desc) (S : List (ℕ × Desc)) :=
  intervals (zeroLoK src p S).1 ((zeroHiK src p S).1 - (zeroLoK src p S).1)

def originalTable (C : Corpus) (db : Dictionary) : List (ℕ × Desc) :=
  db.map fun x => (x.1, corpusDesc (wordAt C) x.2)

end DynApproxIdx.Main.DescLCE


