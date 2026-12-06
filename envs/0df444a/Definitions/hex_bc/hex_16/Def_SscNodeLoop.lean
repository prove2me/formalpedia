-- Prove2me | Definitions.hex_bc.hex_16.Def_SscNodeLoop
-- name    : SscNodeLoop
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:22:22.348557+00:00
-- url     : https://prove2.me/theorems/bc169054-9bbc-5cf5-a63d-c2653c4bbc74
-- title:
--   Finite control for an internal contraction node
-- statement:
--   Iterate grid shifts, interpolation points, exponent prefixes and groups, including child generation, return multiplication and final reconstruction.

import Definitions.hex_60.hex_0d.Def_SscFrameExpr
import Definitions.hex_e7.hex_29.Def_SscNumberedChild
import Definitions.hex_32.hex_33.Def_SscSampleStream
import Definitions.hex_5b.hex_0d.Def_SscSampleCache

namespace Ssc.D1.NodeLoop

open WordCode WordFunction FrameExpr

abbrev E := Expr 2

/-- The constant context stores the extension polynomial, truncation, original scale,
leaf threshold and number of binary interpolation points. -/
def par (j : ℕ) : E := atField (FrameExpr.argument 0) j
def current : E := FrameExpr.argument 1
def field (j : ℕ) : E := atField current j

def modulus := par 0
def levels := par 1
def scale := par 2
def cutoff := par 3
def points := par 4

def phase := field 0
def dir := field 1
def depth := field 2
def prec := field 3
def shift := field 4
def sample := field 5
def rows := field 6
def pairs := field 7
def total := field 8
def frontier := field 9
def digits := field 10
def group := field 11
def product := field 12

def blank : E := FrameExpr.literal []
def zero : E := number 0
def fresh {n} (dir d p : Expr n) := FrameExpr.pack [
    number 0,dir,d,p,number 0,number 0,FrameExpr.literal [],FrameExpr.literal [],FrameExpr.literal [],
    FrameExpr.literal [],FrameExpr.literal [],number 0,FrameExpr.literal []]

def edit (phase : ℕ) (updates : List (ℕ×E)) : E := replace current 13 ((0,number phase)::updates)

/-- Each command carries its opcode, one argument and, for a call, a separate continuation.
The trailer is outside the framing of either preceding field. -/
def command {n} (op : ℕ) (argument trailer : Expr n) := frame (number op) (frame argument trailer)
def again (next : E) := command 0 next blank
def call (child suspended : E) := command 1 child suspended
def finish (value : E) := command 2 value blank
def leaf := command 3 (frame dir prec) blank

def edgeCount : E := ofRoutine (EndpointMachine.readEdges dir.code)
def dim : E := ofRoutine (DirectoryPlan.phase (size scale.code) (size depth.code))
def width : E := ofRoutine (NodeDimensions.phase (size scale.code) (size depth.code))
def gridHalf : E := ofRoutine (NodeDimensions.halfWord (size edgeCount.code) (size dim.code))
def gridCount : E := twice gridHalf
noncomputable def v : E := ofRoutine (NodeDimensions.current (size edgeCount.code) (size dim.code) (size width.code)
  (size prec.code) (size shift.code))
noncomputable def count : E := ofRoutine (NodeDimensions.countWord (size edgeCount.code) (size dim.code)
  (HermiteIndices.level (size shift.code)) (size v.code))
noncomputable def point (alu : BinaryMagnitude.Sound) : E :=
  ofRoutine (SamplePointTape.number alu (size modulus.code) (size sample.code) (size v.code) (size levels.code))

noncomputable def enter : E := branch (below edgeCount cutoff) leaf (again (edit 1 []))

noncomputable def startRow (alu : BinaryMagnitude.Sound) : E :=
  let h := NodeDimensions.multi (size width.code) (size edgeCount.code)
  let cache := frame gridCount rows
  let out := ofRoutine (SampleCache.routine alu (size gridCount.code) (size gridHalf.code) (size width.code) h
    (size prec.code) (size levels.code) modulus.code cache.code)
  branch (below gridCount shift) (finish out) (again (edit 2 [(5,zero),(7,blank)]))

noncomputable def nextPoint (alu : BinaryMagnitude.Sound) : E :=
  let emptySum := ofRoutine (SampleStream.empty alu modulus.code (size v.code) (size levels.code))
  let queue := ofRoutine (GlobalModeTape.queueWord (size count.code) (size v.code))
  let row := frame v pairs
  let addRow := again (edit 1 [(4,inc shift),(5,zero),(6,append rows (frame row blank)),(7,blank)])
  let next := again (edit 3 [(8,emptySum),(9,queue)])
  let skip := again (edit 2 [(5,inc sample),(7,append pairs (append (point alu) emptySum))])
  branch (below points sample) addRow (branch (NodeDimensions.live (size width.code) (size shift.code)) next skip)

noncomputable def nextMode (alu : BinaryMagnitude.Sound) : E :=
  let advance := ofRoutine (ModeCursorTape.moveWord frontier.code)
  let xs := ofRoutine (BinaryMagnitude.skip (first advance).code (constant 1))
  let initial := ofRoutine (SampleStream.start alu modulus.code (size v.code) (size levels.code) xs.code (size count.code))
  let more := again (edit 3 [(9,FrameExpr.rest advance)])
  let emit := again (edit 4 [(9,FrameExpr.rest advance),(10,xs),(11,zero),(12,initial)])
  let finished := again (edit 2 [(5,inc sample),(7,append pairs (append (point alu) total)),(8,blank),(9,blank)])
  branch (equal frontier zero) finished (branch (equal (first advance) zero) more emit)

noncomputable def nextGroup (alu : BinaryMagnitude.Sound) : E :=
  let layout := DirectoryPlan.makeLayout dir.code (size dim.code)
  let child := ofRoutine (NumberedChild.routine alu dir.code modulus.code layout digits.code (size edgeCount.code)
    (size dim.code) (size shift.code) (size group.code) (size v.code) (size levels.code) (size sample.code))
  let addSum := ofRoutine (SampleStream.collect modulus.code (size v.code) (size levels.code) total.code product.code)
  branch (below (number 64) group) (again (edit 3 [(8,addSum),(10,blank),(11,zero),(12,blank)]))
    (call (fresh child (inc depth) v) (edit 4 [(11,inc group)]))

noncomputable def instruction (alu : BinaryMagnitude.Sound) : E :=
  branch (equal phase (number 0)) enter <| branch (equal phase (number 1)) (startRow alu) <|
    branch (equal phase (number 2)) (nextPoint alu) <| branch (equal phase (number 3)) (nextMode alu) (nextGroup alu)

/-- Resume the suspended group loop with the child block in the third input word. -/
noncomputable def resume : Expr 3 :=
  let saved : Expr 3 := FrameExpr.argument 1
  let value : Expr 3 := FrameExpr.argument 2
  let subst := fun j : Fin 2=>if j=0 then FrameExpr.argument (0:Fin 3) else saved
  let precision := compose v.code (fun j=>(subst j).code)
  let w := atField (FrameExpr.argument (0:Fin 3)) 0
  let ell := atField (FrameExpr.argument (0:Fin 3)) 1
  let out := ofRoutine (SampleStream.factor w.code (size precision) (size ell.code) (atField saved 12).code value.code)
  replace saved 13 [(12,out)]

end Ssc.D1.NodeLoop


