-- Prove2me | Definitions.hex_58.hex_5e.Def_DynApproxIdx_Main_NativeNumericTagOrder
-- name    : DynApproxIdx_Main_NativeNumericTagOrder
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:40:40.245548+00:00
-- url     : https://prove2.me/theorems/585ef6f2-c021-51ad-91a9-abec5f79aaae
-- title:
--   Compare numerical errata tags through their physical row references
-- statement:
--   The existing merge sorter can order reference ranks by their stored numerical tag, with a constant-time RAM comparator.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_9f.hex_ae.Def_DynApproxIdx_Main_NativeMergeCatalog

namespace DynApproxIdx.Main.NativeNumericTagOrder
open RangeTree.RAM
open RangeTree.RAM.Expr (reg)
open NativeRopePrefix (value)
open NativeMergeCatalog

def readTag (r : ℕ) := Expr.load (value 30+(Expr.load (reg r)%value 25))
def program := Cmd.ifLt (readTag 61) (readTag 60) (.set 22 0) (.set 22 1)

structure Input (m : Model) (base count : ℕ) (tag : ℕ→ℕ) : Prop where
  low : 128 ≤ base
  region : base+count < m.R
  scratch : 128 ≤ m.g ∧ m.g+32 < m.R
  nonempty : 0 < count
  code : m.compare=program
  work : 2 ≤ m.budget
  key : ∀j,m.key j=[tag (j%count)]
  stable : ∀s x,m.valid s → m.valid (s.put 22 x)
  protectedKeys : ¬m.kept 22
  layout : ∀s,m.valid s → s.mem (m.g+30)=base ∧ s.mem (m.g+25)=count ∧
    ∀j,j < count → s.mem (base+j)=tag j ∧ tag j < m.R

def Spec : Prop := ∀ (m : Model) (base count : ℕ) (tag : ℕ→ℕ),
  Input m base count tag → Oracle m ∧ m.compare.room
end DynApproxIdx.Main.NativeNumericTagOrder


