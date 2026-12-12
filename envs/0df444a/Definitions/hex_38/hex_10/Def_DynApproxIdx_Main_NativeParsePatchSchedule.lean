-- Prove2me | Definitions.hex_38.hex_10.Def_DynApproxIdx_Main_NativeParsePatchSchedule
-- name    : DynApproxIdx_Main_NativeParsePatchSchedule
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T08:41:37.561802+00:00
-- url     : https://prove2.me/theorems/3810916c-8d65-5600-a7fb-f2ff23b53755
-- title:
--   Build the semantic patch schedule across parse levels
-- statement:
--   Starting from a localized edit of the raw text, propagate the patch level by level through the old measured parse trees. At each pass the updated tree represents the edited level, the next patch applies between old and new compressed texts, and its two boundaries grow by at most two tokens. After $j$ passes each side has grown by at most $2j$.
-- source:
--   Dynamic Approximate Text Indexing, multi-level parsing and local edit propagation.

import Definitions.hex_96.hex_d0.Def_DynApproxIdx_Main_NativeParsePatchLift
import Definitions.hex_6a.hex_8b.Def_DynApproxIdx_Main_NativeGoodTextImage

namespace DynApproxIdx.Main.NativeParsePatchSchedule
open LocalParseSplice MeasuredSequence MeasuredParseEndpoints NativeParsePatchLift NativeGoodTextImage

/-- The patch at level zero is the prepared raw edit. At each following level,
propagate the preceding patch through that level's old measured parse tree. -/
def patchAt (ops : ℕ → FragmentPass) (trees : ℕ → Seq ParseSymbol Info)
    (initial : Patch) : ℕ → Patch
  | 0 => initial
  | j+1 => (levelStep (ops j) (trees j) (patchAt ops trees initial j)).2

/-- A sound old parse hierarchy determines a valid localized edit patch at every
compressed level, with at most two additional boundary tokens per pass. -/
def Spec : Prop :=
  ∀ (H : ℕ) (ops : ℕ → FragmentPass) (trees : ℕ → Seq ParseSymbol Info)
    (before after : Tokens) (initial : Patch),
    applies initial before after →
    (∀ j, j < H → Sound (MeasuredParseEndpoints.ops (ops j)) (trees j) ∧
      flatten (trees j) = levelText ops before j) →
    ∀ j, j ≤ H →
      applies (patchAt ops trees initial j) (levelText ops before j) (levelText ops after j) ∧
      (patchAt ops trees initial j).old.length ≤ initial.old.length + 2*j ∧
      (patchAt ops trees initial j).new.length ≤ initial.new.length + 2*j

end DynApproxIdx.Main.NativeParsePatchSchedule


