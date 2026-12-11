-- Prove2me | Definitions.hex_c2.hex_bd.Def_DynApproxIdx_Main_NativeParseLevelsSoundAdvance
-- name    : DynApproxIdx_Main_NativeParseLevelsSoundAdvance
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T15:45:40.793046+00:00
-- url     : https://prove2.me/theorems/c2bd664d-f944-55a9-87d5-145adc94979f
-- title:
--   Persistent parse image with a soundness invariant
-- statement:
--   A single parse-level repair updates the persistent runtime image and the level's soundness invariant together, while preserving the high-address condition on the companion allocations.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_6a.hex_b4.Def_DynApproxIdx_Main_NativeParseLevelsSound
import Definitions.hex_ea.hex_bf.Def_DynApproxIdx_Main_NativeParseLevelsAdvance

namespace DynApproxIdx.Main.NativeParseLevelsSoundAdvance
open FixedScaleController DirectoryParseRepair NativeEditFringes NativeNumericFormation
open RangeTree.RAM NativeMeasuredSplice OrderedNameTable NativeParseLevels
open NativeParseLevelsAdvance NativeParseLevelsSound NativeExecuteEditLayer
open NativeParseLevelsKeep (Separated)
open Classical

/-- A parse image paired with soundness of each stored level. -/
def ImageWithSound (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s : NatState) : Prop :=
  Image ops arenas D H top U rows xs dones decs names s ∧ Family H xs

/-- Advancing one repaired level preserves both the persistent image and soundness of its tree
family. -/
def Spec : Prop :=
  ∀ (ops : ℕ → FragmentPass) (arenas : Pass → Arena) (D H top U : ℕ)
    (rows : ℕ → PassRow) (xs : ℕ → Table) (dones : Pass → Finset ℕ)
    (decs : ℕ → ℕ → ParseSymbol) (names : ℕ → ParseSymbol → ℕ) (s d : NatState)
    (j words : ℕ) (p : Plan) (done : Finset ℕ) (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ),
    ImageWithSound ops arenas D H top U rows xs dones decs names s → j < H →
    Separated ops arenas H → (∀ mo,highReady (minSource D H) (dones mo)) → top+words ≤ U →
    p.current.original = xs j →
    Output (NativeParseInfo.kind (ops j)) (arenaAt ops arenas j) j H D top words (rows j)
      p.current.result (doneAt ops dones j) done s d →
    (∀ t ∈ p.current.result,
      PreparedParseContexts.faithful (ops j) dec name (SignatureArena.encode t)) →
    ImageWithSound ops arenas D H (top+words) U
      (Function.update rows j (repairedRow (rows j) (d.mem 54) p.current.result))
      (Function.update xs j p.current.result) (Function.update dones (NativeParseInfo.kind (ops j)) done)
      (Function.update decs j dec) (Function.update names j name) d ∧
    ∀ mo, highReady (minSource D H)
      (Function.update dones (NativeParseInfo.kind (ops j)) done mo)
end DynApproxIdx.Main.NativeParseLevelsSoundAdvance


