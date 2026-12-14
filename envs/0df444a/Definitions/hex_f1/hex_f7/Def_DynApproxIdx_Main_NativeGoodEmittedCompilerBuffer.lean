-- Prove2me | Definitions.hex_f1.hex_f7.Def_DynApproxIdx_Main_NativeGoodEmittedCompilerBuffer
-- name    : DynApproxIdx_Main_NativeGoodEmittedCompilerBuffer
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-14T00:59:07.877903+00:00
-- url     : https://prove2.me/theorems/f1f75795-e8bf-5478-99f7-c9a8fe8d33aa
-- title:
--   Serialized emitted rows provide the next compiler buffer
-- statement:
--   For an edit plan, the executor writes the newly emitted replacement rows at the advertised source address in serialized form. Interpreting those same rows as a `NativeReplacementTree` buffer yields the identical memory array. This identifies the edit executor’s published row array with the next parse-level compiler’s input buffer.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Section 9 (dynamic parse maintenance). This is a formal interface lemma connecting consecutive parse-repair layers.

import Definitions.hex_bc.hex_a8.Def_DynApproxIdx_Main_NativeConcretePlanPatchRows

namespace DynApproxIdx.Main.NativeGoodEmittedCompilerBuffer
open DynBrooks NativeExecuteEditLayer NativeFinishEditPatch NativeNumericFormation
open NativeReplacementTree NativeConcretePlanPatchRows TemporarySideJournal

/-- The edit executor publishes the next replacement rows as a serialized `named` array.
Those same rows, viewed through the compiler's `buffer` representation, occupy that array. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (p : Plan) (so sn wo wn root : ℕ)
    (L' L'' : List ParseSymbol) (u v : Config bits),
    let b := p.relay so sn L' L''
    Emitted p b wo wn root u v →
      wordsAt (observe v).mem b.newSrc
        (NativeReplacementTree.buffer p.current.widths
          (NativeReplacementTree.namedRows b.newTable b.newRows))

end DynApproxIdx.Main.NativeGoodEmittedCompilerBuffer


