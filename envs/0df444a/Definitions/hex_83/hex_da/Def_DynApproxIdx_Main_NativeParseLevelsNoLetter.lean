-- Prove2me | Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter
-- name    : DynApproxIdx_Main_NativeParseLevelsNoLetter
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T21:49:04.220746+00:00
-- url     : https://prove2.me/theorems/83dab781-0837-59af-a78c-c25bf04f96c1
-- title:
--   The non-letter key invariant advances with a sound parse image
-- statement:
--   Strengthen the persistent parse image with a level-by-level restriction that stored labels are power or pair keys. When a real parse level is replaced by the local measured splice of its old dictionary and compiled replacement rows, the updated image and every mode's high-water bound survive, and the non-letter restriction remains true at the changed level and every untouched level.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_c2.hex_bd.Def_DynApproxIdx_Main_NativeParseLevelsSoundAdvance
import Definitions.hex_4b.hex_a8.Def_DynApproxIdx_Main_NativeEditLayerNoLetter

namespace DynApproxIdx.Main.NativeParseLevelsNoLetter
open DynBrooks FixedScaleController DirectoryParseRepair NativeNumericFormation NativeMeasuredSplice OrderedNameTable RangeTree.RAM
open NativeParseLevels NativeParseLevelsAdvance NativeParseLevelsSoundAdvance NativeEditLayerNoLetter Classical

/-- The sound parse image, strengthened with the non-letter key invariant required by the
measured companion replay when a later edit selects an old parse level. -/
def ImageWithNoLetter (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s : NatState) : Prop :=
  ImageWithSound ops arenas D H top U rows xs dones decs names s ∧
  ∀ j, j < H → NoLetter (xs j)

/-- Keep the non-letter dictionary invariant together with parse-image soundness and the
per-mode source high-water bounds after one real level replacement. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s d : NatState)
    (j words : ℕ) (p : NativeExecuteEditLayer.Plan) (done : Finset ℕ)
    (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s → j < H →
    NativeParseLevelsKeep.Separated ops arenas H →
    (∀ mo, DirectoryParseRepair.highReady (DirectoryParseRepair.minSource D H) (dones mo)) →
    top + words ≤ U → p.current.original = xs j →
    DirectoryParseRepair.Output (NativeParseInfo.kind (ops j)) (NativeParseLevels.arenaAt ops arenas j)
      j H D top words (rows j) p.current.result (NativeParseLevels.doneAt ops dones j) done s d →
    (∀ t ∈ p.current.result,
      PreparedParseContexts.faithful (ops j) dec name (SignatureArena.encode t)) →
    ImageWithNoLetter ops arenas D H (top + words) U
      (Function.update rows j (NativeParseLevelsAdvance.repairedRow (rows j) (d.mem 54) p.current.result))
      (Function.update xs j p.current.result)
      (Function.update dones (NativeParseInfo.kind (ops j)) done)
      (Function.update decs j dec) (Function.update names j name) d ∧
    ∀ mo, DirectoryParseRepair.highReady (DirectoryParseRepair.minSource D H)
      (Function.update dones (NativeParseInfo.kind (ops j)) done mo)
end DynApproxIdx.Main.NativeParseLevelsNoLetter


