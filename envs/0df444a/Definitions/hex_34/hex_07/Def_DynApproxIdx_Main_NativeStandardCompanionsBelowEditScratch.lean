-- Prove2me | Definitions.hex_34.hex_07.Def_DynApproxIdx_Main_NativeStandardCompanionsBelowEditScratch
-- name    : DynApproxIdx_Main_NativeStandardCompanionsBelowEditScratch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T17:43:35.677423+00:00
-- url     : https://prove2.me/theorems/3407d629-baeb-5973-a6a6-127a3ddb7378
-- title:
--   Bound the standard companion planes below edit scratch
-- statement:
--   For the standard dynamic parse arenas, run and pair companion records have 32 cells per ordinal, with their planes starting at one scale and thirty four scales respectively. When the scale is at least 160, every companion cell lies above the parse scale and below the scratch region reserved for edit-buffer preparation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal support theorem for the native good edit handler construction of DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_31.hex_0a.Def_DynApproxIdx_Main_NativeParseLevelsInit

namespace DynApproxIdx.Main.NativeStandardCompanionsBelowEditScratch
open NativeParseLevels NativeParseLevelsInit NativeMeasuredSplice MeasuredSpliceCompanion
open NativeNumericFormation

/-- In the standard run and pair arenas, every 32-word companion record lies between
the parse-arena base and the scratch region used by edit-buffer preparation. -/
def Spec : Prop :=
  ∀ (R B jobs U H : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → Arena),
    arenas = NativeParseLevelsInit.arenas R B jobs U H →
    160 ≤ U →
    ∀ l < H, ∀ q < U, ∀ k < 32,
      U ≤ base (arenaAt ops arenas l).C q + k ∧
      base (arenaAt ops arenas l).C q + k < DualPatchFringes.scratch U + 26

end DynApproxIdx.Main.NativeStandardCompanionsBelowEditScratch


