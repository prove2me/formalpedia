-- Prove2me | Definitions.hex_21.hex_38.Def_DynApproxIdx_Main_NativeEmittedReplacementRowReferenceBounds
-- name    : DynApproxIdx_Main_NativeEmittedReplacementRowReferenceBounds
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T13:29:33.93776+00:00
-- url     : https://prove2.me/theorems/2138857f-7f9d-5f0a-9bf4-5f86cb1a5ce0
-- title:
--   Emitted patch rows have valid final vocabulary identifiers
-- statement:
--   For a successful edit-layer emission, every identifier in the newly emitted physical replacement rows is strictly below the length of the final emitted vocabulary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal runtime invariant supporting the fixed-scale dynamic parse hierarchy.

import Definitions.hex_1e.hex_66.Def_DynApproxIdx_Main_NativeExecuteEditLayer

namespace DynApproxIdx.Main.NativeEmittedReplacementRowReferenceBounds
open NativeExecuteEditLayer NativeFinishEditPatch NativeReplacementTree NumericParsePass

/-- The emitted new-row stream is spelled in the final vocabulary, so every ID physically
stored in its replacement rows is a valid index in that vocabulary. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (p : Plan) (b : RelayData) (wo wn root : ℕ)
    (s d : DynBrooks.Config bits),
    Emitted p b wo wn root s d →
    ∀ r ∈ NativeReplacementTree.namedRows b.newTable b.newRows, r.2 < b.L''.length

end DynApproxIdx.Main.NativeEmittedReplacementRowReferenceBounds


