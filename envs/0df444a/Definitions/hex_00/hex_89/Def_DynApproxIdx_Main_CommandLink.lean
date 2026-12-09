-- Prove2me | Definitions.hex_00.hex_89.Def_DynApproxIdx_Main_CommandLink
-- name    : DynApproxIdx_Main_CommandLink
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:21:41.860766+00:00
-- url     : https://prove2.me/theorems/008916b3-f1c4-51f1-95a2-a150f6125cb2
-- title:
--   Scratch layout, numeric width and state agreement for the range-tree command compiler
-- statement:
--   Every bounded trace of a fixed command with sufficient word width executes at its actual entry in an arbitrary surrounding native program with constant overhead per source instruction. All earlier native PCs remain inside the linked fragment, no input boundary completes early, the coin cursor is preserved throughout, and every prefix adds at most one occupied word per executed instruction.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 3 and 8, concrete RAM implementation and Fact 8.3. Reuses the verified public range-tree command language and the compilation argument of compiled_fragments.

import Definitions.hex_8a.hex_77.Def_DynApproxIdx_Main_RangeTreeProgram
import Definitions.hex_60.hex_b1.Def_DynApproxIdx_Main_Run
namespace DynApproxIdx.Main.RangeTree.RAM
def Expr.need : Expr → ℕ
  | .lit _ => 2
  | .reg _ => 1
  | .load e => e.need
  | .bin _ a b => max 3 (max a.need (b.need+1))

def Agrees {w} (s : State w) (m : ℕ → ℕ) := ∀ i, Outside 64 i → (s.mem i).toNat = m i

structure Matches {w} (s : NatState) (v : State w) : Prop where
  mem : Agrees v s.mem
  input : v.input = s.input
  output : v.output = s.output

def Cmd.room : Cmd → Prop
  | .skip => True
  | .set r e => r < 64 ∧ 64+e.need ≤ 128
  | .read r => r < 64
  | .write e => 64+e.need ≤ 128
  | .store a e => 64+a.need ≤ 128 ∧ 65+e.need ≤ 128
  | .seq x y => x.room ∧ y.room
  | .ifLt a b x y => (64+a.need ≤ 128 ∧ 65+b.need ≤ 128) ∧ x.room ∧ y.room
  | .whileLt a b x => (64+a.need ≤ 128 ∧ 65+b.need ≤ 128) ∧ x.room

def Expr.degree : Expr → ℕ
  | .lit _ | .reg _ => 1
  | .load a => a.degree
  | .bin _ a b => 2 * max a.degree b.degree

def Cmd.degree : Cmd → ℕ
  | .skip | .read _ => 1
  | .set _ e | .write e => e.degree
  | .store a e => max a.degree e.degree
  | .seq x y => max x.degree y.degree
  | .ifLt a b x y => max (max a.degree b.degree) (max x.degree y.degree)
  | .whileLt a b x => max (max a.degree b.degree) x.degree

end DynApproxIdx.Main.RangeTree.RAM


