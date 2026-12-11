-- Prove2me | Definitions.hex_4e.hex_12.Def_DynApproxIdx_Main_NativeParseLevelsNoLetterInit
-- name    : DynApproxIdx_Main_NativeParseLevelsNoLetterInit
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T21:51:34.222144+00:00
-- url     : https://prove2.me/theorems/4e12e8d1-9ccf-5a87-af63-6ed41f1f5aef
-- title:
--   The empty initialized parse image satisfies the non-letter key invariant
-- statement:
--   Initialization begins with an empty text and an empty dictionary at every parse level. Therefore the parse image's additional restriction that stored dictionary labels are power or pair keys already holds, alongside the established sound-image invariant.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter
import Definitions.hex_d2.hex_e3.Def_DynApproxIdx_Main_NativeParseLevelsSoundInit

namespace DynApproxIdx.Main.NativeParseLevelsNoLetterInit
open FixedScaleController DirectoryParseRepair NativeNumericFormation RangeTree.RAM
open NativeParseLevels NativeParseLevelsInit NativeParseLevelsNoLetter NativeParseLevelsSoundInit

/-- The empty initial text has empty per-level dictionaries, so the strengthened image begins
with the non-letter key invariant already established. -/
def Spec : Prop :=
  ∀ (b power k s : ℕ) (before after : NatState) (R B jobs : ℕ)
    (ops : ℕ → FragmentPass) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ),
    let U := arenaSize b power s
    let H := levels b s
    Initialized b power k s before after → (∀ i, before.mem i = 0) →
    (∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) →
    B < R → 128 ≤ U → 66*U+32 ≤ jobs → jobs+U+1 < R → H+1 < R →
    firstSource b s ≤ U → (71+H)*U < R →
    NativeParseLevelsNoLetter.ImageWithNoLetter ops (arenas R B jobs U H)
      directory H (firstSource b s) U
      (rows U) (fun _ => none) (fun _ => ∅) decs names after
end DynApproxIdx.Main.NativeParseLevelsNoLetterInit


