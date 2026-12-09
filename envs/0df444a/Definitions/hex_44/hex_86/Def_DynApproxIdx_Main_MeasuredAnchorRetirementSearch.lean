-- Prove2me | Definitions.hex_44.hex_86.Def_DynApproxIdx_Main_MeasuredAnchorRetirementSearch
-- name    : DynApproxIdx_Main_MeasuredAnchorRetirementSearch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T20:04:38.391999+00:00
-- url     : https://prove2.me/theorems/44861e0c-44cd-5f0c-817b-648adb820b03
-- title:
--   Native lookup of a live frozen anchor at a raw text coordinate
-- statement:
--   Select the first crossing gap, count the live stable identifiers before it and select the next live identifier, checking its current raw position.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_04.hex_a3.Def_DynApproxIdx_Main_MeasuredAnchorPathCopy

namespace DynApproxIdx.Main.MeasuredAnchorRetirementSearch
open MeasuredAnchorRAMLookup RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open SignatureArena (cell)

/-- Count the live stable IDs strictly preceding the first gap whose
right endpoint is at least the requested raw coordinate. -/
def beforeLive (t : Tree) (center : ℕ) :=
  if 0<center then (choose .letters .live 0 (center-1) t).skipped else 0
def candidate (t : Tree) (count : ℕ) := (choose .live .rows 0 count t).skipped
def centerOf (t : Tree) (id : ℕ) :=
  let v:=choose .rows .letters 0 id t
  v.skipped+v.item.letters
def findId (t : Tree) (center : ℕ) : Option ℕ :=
  if weight .letters t<center then none else
    let missed:=beforeLive t center
    if missed<weight .live t then
      let i:=candidate t missed
      if center<centerOf t i then none else some i
    else none

/-- Input register 47 holds the immutable root, and 48 the raw coordinate.
Register 46 returns 0 for no result, or the stable ordinal plus one. -/
def search (axis tally : Axis) (key : Expr) :=
  Cmd.seq (.set 51 key) (.seq (.set 50 (reg 47)) (program axis tally))
def getBefore := Cmd.ifLt 0 (reg 48) (search .letters .live (reg 48-1)) (.set 52 0)
def checkCandidate := Cmd.seq (search .live .rows (reg 52)) (.seq (.set 46 (reg 52+1))
  (.seq (search .rows .letters (reg 52))
    (.ifLt (reg 48) (reg 52+cell 50 7) (.set 46 0) .skip)))
def locateCmd := Cmd.ifLt (cell 47 7) (reg 48) (.set 46 0)
  (.seq getBefore (.ifLt (reg 52) (cell 47 8) checkCandidate (.set 46 0)))

def codeOf (x : Option ℕ) := (x.map (·+1)).getD 0

def sameOutside (s out : NatState) :=
  out.input=s.input ∧ out.output=s.output ∧
  ∀ i,i≠46 → i≠50 → i≠51 → i≠52 → out.mem i=s.mem i

end DynApproxIdx.Main.MeasuredAnchorRetirementSearch


