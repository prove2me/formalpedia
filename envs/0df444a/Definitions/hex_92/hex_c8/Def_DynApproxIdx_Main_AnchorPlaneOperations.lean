-- Prove2me | Definitions.hex_92.hex_c8.Def_DynApproxIdx_Main_AnchorPlaneOperations
-- name    : DynApproxIdx_Main_AnchorPlaneOperations
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:17:33.550144+00:00
-- url     : https://prove2.me/theorems/92c8d9b8-c45d-58a2-a314-f0df262764cf
-- title:
--   Decremental two-sided range planes preserving original text-anchor identifiers
-- statement:
--   A caller passes four rectangle coordinates in registers 51 through 54. An actual native query returns zero or a stable text-anchor identifier plus one in register 57. It succeeds exactly when the selected plane has a live point in the rectangle, costs quadratic time in the tree height, and preserves every heap word and both external streams.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, the prepared rectangle planes in the dynamic two-sided index.

import Definitions.hex_75.hex_ab.Def_DynApproxIdx_Main_AnchorPlaneRows
import Definitions.hex_0c.hex_b0.Def_DynApproxIdx_Main_RectangleWitnessRegister
namespace DynApproxIdx.Main.AnchorPlaneOperations
open RangeTree RangeTree.RAM RangeTableArenas BuildingRangeTables AnchorPlaneRows RectangleWitness
open RangeTree.RAM.Expr (reg)

def localState (base bank:ℕ) (s:NatState) : NatState :=
  {s with mem:=fun i=>if i<128 then s.mem i else s.mem (cell base bank i)}

def IDs (base bank:ℕ) (m:ℕ→ℕ) (pts:Points) := ∀i<pts.length,
  m (identifier base bank i)=(point pts i).2.2

def Ready (base bank:ℕ) (s:NatState) (pts:Points) (active:Set ℕ) :=
  Layout (localState base bank s).mem pts active ∧ IDs base bank s.mem pts

/-- Stable row identifiers in field 57 are translated to immutable text-anchor
identifiers. The external streams are reserved for the surrounding index. -/
def resolve := Cmd.ifLt 0 (reg 57)
  (.set 57 (.load (target true (128+(reg 57-1)))+1)) .skip
def lookup := Cmd.seq (embedCmd localQuery) resolve

/-- Accept the physical-row identifier from register 50. -/
def eraseBody := match eraseCmd with | .seq _ body=>body | _=>.skip
def erase := embedCmd eraseBody
end DynApproxIdx.Main.AnchorPlaneOperations


