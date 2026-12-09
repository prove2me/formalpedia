-- Prove2me | Definitions.hex_a0.hex_47.Def_DynApproxIdx_Main_AnchorReportBuffer
-- name    : DynApproxIdx_Main_AnchorReportBuffer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:25:14.605612+00:00
-- url     : https://prove2.me/theorems/a0472b9b-8b12-5825-af4f-7a11e7cefc1e
-- title:
--   Reusable physical result buffers for a two-sided anchor plane
-- statement:
--   An in-memory rectangle query records every live matching point row exactly once. Native instructions take time proportional to the squared tree height plus the number of results. External input, output, all table entries outside the buffer, and the original identifiers are preserved. The cursor starts at zero.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, the report-all subroutine and stable text-anchor lookup.

import Definitions.hex_92.hex_c8.Def_DynApproxIdx_Main_AnchorPlaneOperations
namespace DynApproxIdx.Main.AnchorReportBuffer
open RangeTree RangeTree.RAM RangeTableArenas AnchorPlaneOperations
open RangeTree.RAM.Expr (reg)

def bufferSlot (base number j:ℕ) := cell base number (128+j)
def pointer := (reg 59+128)+.bin .pair (reg 60) (128+reg 61)

def readOnly : Cmd → Bool
  | .read _ | .store _ _ => false
  | .seq x y | .ifLt _ _ x y => readOnly x && readOnly y
  | .whileLt _ _ x => readOnly x
  | _ => true

/-- Run table reads in the selected plane and divert each point-row write to
the indexed buffer. The buffer handle is in 60 and its count is in 61. -/
def collect : Cmd → Cmd
  | .write e => .seq (.store pointer (embed e)) (incr 61)
  | .ifLt a b x y => .ifLt (embed a) (embed b) (collect x) (collect y)
  | .whileLt a b x => .whileLt (embed a) (embed b) (collect x)
  | .seq x y => .seq (collect x) (collect y)
  | c => embedCmd c

def dropReads : ℕ→Cmd→Cmd
  | n+1,.seq (.read _) rest=>dropReads n rest
  | _,c=>c
def body:=dropReads 4 reportCmd
def query:=Cmd.seq (.set 61 0) (.seq (collect body) (.set 62 0))
def Saved (base number:ℕ) (s:NatState) (xs:List ℕ):=s.mem 61=xs.length ∧
  ∀j i,xs[j]?=some i → s.mem (bufferSlot base number j)=i
def Unwritten (base number n j:ℕ):=128 ≤ j ∧ ∀i<n,j≠bufferSlot base number i

/-- Cursor 62 walks the buffer filled by the last query. A zero in 57
signals the end; otherwise it is the next original anchor identifier plus one. -/
def next := Cmd.ifLt (reg 62) (reg 61)
  (.seq (.set 57 (.load (((reg 59+128)+.bin .pair (reg 58+1) (128+
    .load ((reg 59+128)+.bin .pair (reg 60) (128+reg 62)))))+1)) (incr 62))
  (.set 57 0)
end DynApproxIdx.Main.AnchorReportBuffer


