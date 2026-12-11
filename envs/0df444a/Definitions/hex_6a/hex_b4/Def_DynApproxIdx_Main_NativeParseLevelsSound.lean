-- Prove2me | Definitions.hex_6a.hex_b4.Def_DynApproxIdx_Main_NativeParseLevelsSound
-- name    : DynApproxIdx_Main_NativeParseLevelsSound
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T15:41:45.032262+00:00
-- url     : https://prove2.me/theorems/6ab45b9c-b505-56f2-a90e-6964a307327f
-- title:
--   Soundness invariant for all stored parse levels
-- statement:
--   If every parse level stores a sound ordered-name tree, then repairing one level preserves soundness of the family, provided the plan's source tree is exactly the one stored at that level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_45.hex_b0.Def_DynApproxIdx_Main_NativeEditLayerResultSound

namespace DynApproxIdx.Main.NativeParseLevelsSound
open NativeExecuteEditLayer OrderedNameTable MeasuredSequence

/-- Every stored level has a sound ordered-name tree. -/
def Family (H : ℕ) (xs : ℕ → Table) : Prop :=
  ∀ j, j < H → Sound orderOps (xs j)

/-- Updating one level with a plan whose source is that level preserves soundness of the family. -/
def Spec : Prop :=
  ∀ (H : ℕ) (xs : ℕ → Table) (j : ℕ) (p : Plan),
    Family H xs → j < H → p.current.original = xs j →
    Family H (Function.update xs j p.current.result)
end DynApproxIdx.Main.NativeParseLevelsSound


