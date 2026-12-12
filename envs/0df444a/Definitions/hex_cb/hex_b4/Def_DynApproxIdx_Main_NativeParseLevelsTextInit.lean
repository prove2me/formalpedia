-- Prove2me | Definitions.hex_cb.hex_b4.Def_DynApproxIdx_Main_NativeParseLevelsTextInit
-- name    : DynApproxIdx_Main_NativeParseLevelsTextInit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T07:05:17.16415+00:00
-- url     : https://prove2.me/theorems/cbb40611-173d-5f77-bc13-2612f890f847
-- title:
--   Empty-text semantics of an initialized parse hierarchy
-- statement:
--   For any finite sequence of run-compression and half-compression passes, the standard empty parse hierarchy decodes to the empty token string at every level.
-- source:
--   Derived from the initialized hierarchy and the definitions of run and half compression.

import Definitions.hex_29.hex_c7.Def_DynApproxIdx_Main_NativeEditFringes
import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes

namespace DynApproxIdx.Main.NativeParseLevelsTextInit
open NativeEditFringes OrderedNameTable DualPatchFringes

/-- The token string represented at parse level `j` when the source text is empty. -/
def emptyTextAt (ops : ℕ → FragmentPass) : ℕ → List ParseSymbol
  | 0 => []
  | j+1 => (ops j).apply (emptyTextAt ops j)

/-- The standard initialized hierarchy has the right decoded text at every level. -/
def EmptyHierarchy (H : ℕ) (ops : ℕ → FragmentPass)
    (decs : ℕ → ℕ → ParseSymbol) : Prop :=
  ∀ j, j < H → NativeEditFringes.sequence (decs j)
    (DualPatchFringes.form (none : OrderedNameTable.Table)) = emptyTextAt ops j

def Spec : Prop :=
  ∀ (H : ℕ) (ops : ℕ → FragmentPass) (decs : ℕ → ℕ → ParseSymbol),
    EmptyHierarchy H ops decs

end DynApproxIdx.Main.NativeParseLevelsTextInit


