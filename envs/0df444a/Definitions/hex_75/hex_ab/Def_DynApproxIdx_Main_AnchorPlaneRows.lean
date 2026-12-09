-- Prove2me | Definitions.hex_75.hex_ab.Def_DynApproxIdx_Main_AnchorPlaneRows
-- name    : DynApproxIdx_Main_AnchorPlaneRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T21:15:25.466687+00:00
-- url     : https://prove2.me/theorems/75abbd55-f6a0-5da6-aec7-5fe52a5a9c10
-- title:
--   Generated rectangle rows and their stable identifier table
-- statement:
--   A single fixed native fragment appends one generated coordinate pair and its stable dictionary identifier. It allocates exactly the next row of its x/y and insertion-order columns and writes the identifier into an independent side table. It returns the incremented row count without external input, output or random words.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Fact 8.3, the physical point records of a two-sided dictionary.

import Definitions.hex_83.hex_cf.Def_DynApproxIdx_Main_BuildingRangeTables
namespace DynApproxIdx.Main.AnchorPlaneRows
open RangeTree RangeTree.RAM RangeTableArenas BuildingRangeTables
open RangeTree.RAM.Expr (reg)

def column (base bank f i:ℕ) := cell base bank (addr f 0 0 i)
def identifier (base bank i:ℕ) := cell base (bank+1) (128+i)

/-- Table numbers bank and bank+1 are reserved together. The former contains
the range tree, and the latter contains immutable anchor identifiers. -/
def Rows (base bank:ℕ) (m:ℕ→ℕ) (pts:Points) := m 4=pts.length ∧ ∀i<pts.length,
  m (column base bank 0 i)=(point pts i).1 ∧ m (column base bank 1 i)=(point pts i).2.1 ∧
  m (column base bank 7 i)=i ∧ m (identifier base bank i)=(point pts i).2.2

def target (payload:Bool) (localAddr:Expr) :=
  reg 59+128+.bin .pair (if payload then reg 58+1 else reg 58) localAddr

def writeRow := cmds [
  .store (target false (address 0 0 0 (reg 4))) (reg 51),
  .store (target false (address 1 0 0 (reg 4))) (reg 52),
  .store (target false (address 7 0 0 (reg 4))) (reg 4),
  .store (target true (128+reg 4)) (reg 53),incr 4]
def install (s:NatState) (base bank i x y id:ℕ) :=
  let a:=s.put (column base bank 0 i) x
  let b:=a.put (column base bank 1 i) y
  let c:=b.put (column base bank 7 i) i
  (c.put (identifier base bank i) id).put 4 (i+1)
end DynApproxIdx.Main.AnchorPlaneRows


