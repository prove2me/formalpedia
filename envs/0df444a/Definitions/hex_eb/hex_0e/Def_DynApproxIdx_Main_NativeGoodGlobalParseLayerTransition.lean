-- Prove2me | Definitions.hex_eb.hex_0e.Def_DynApproxIdx_Main_NativeGoodGlobalParseLayerTransition
-- name    : DynApproxIdx_Main_NativeGoodGlobalParseLayerTransition
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T07:42:42.993608+00:00
-- url     : https://prove2.me/theorems/eb0ec9c9-6872-5e50-b0c8-3aac2421f5bb
-- title:
--   A completed parse-layer transition preserves the no-letter parse image and global dictionary image together
-- statement:
--   When one completed layer both repairs its parse table and publishes its global dictionary update, the strengthened parse image and the separate global dictionary placement/model/floor invariant advance to the same output state.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Synchronized parse-level and global dictionary maintenance for Theorem 1.1.

import Definitions.hex_30.hex_4a.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryImage
import Definitions.hex_83.hex_da.Def_DynApproxIdx_Main_NativeParseLevelsNoLetter

namespace DynApproxIdx.Main.NativeGoodGlobalParseLayerTransition
open NativeGoodGlobalDictionaryImage NativeParseLevelsNoLetter
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin NativeParseLevelsSoundAdvance
open NativePatchRelay NativeFinishEditPatch NumericParsePass NativeRunBoundaries NativePatchEmission
open NativeNumericFormation NativeMeasuredSplice FixedScaleController DirectoryParseRepair
open SignatureProvenance SignatureArena RangeTree.RAM
open Classical

/-- One successful parse-layer edit advances the no-letter per-level parse image and the separate
global name dictionary at the same machine state. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ D H top U : ℕ)
    (ops : ℕ → FragmentPass) (arenas : Pass → Arena)
    (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s d : NatState)
    (j words : ℕ) (p : NativeExecuteEditLayer.Plan) (done : Finset ℕ)
    (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (wo wn root so sn : ℕ) (L' L'' : List ParseSymbol)
    (u v : DynBrooks.Config bits),
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    Holds σ p.radix top (SignatureArena.observe u) →
    SignatureArena.observe u = s → SignatureArena.observe v = d →
    j < H → NativeParseLevelsKeep.Separated ops arenas H →
    (∀ mo, DirectoryParseRepair.highReady (DirectoryParseRepair.minSource D H) (dones mo)) →
    top + words ≤ U → p.current.top = top → p.current.original = xs j →
    DirectoryParseRepair.Output (NativeParseInfo.kind (ops j))
      (NativeParseLevels.arenaAt ops arenas j) j H D top words (rows j)
      p.current.result (NativeParseLevels.doneAt ops dones j) done s d →
    (∀ t ∈ p.current.result,
      PreparedParseContexts.faithful (ops j) dec name (SignatureArena.encode t)) →
    optionPlaced p.radix (RangeTree.RAM.cap σ) top s (header + 9) p.dictionary ∧
    NumericParsePass.models p.dictionary p.vocabulary ∧
    (∀ i ∈ SignatureProvenance.optional s (header + 9) p.dictionary, 160 ≤ i) →
    p.root = s.mem (header + 9) →
    NativeExecuteEditLayer.Emitted p (p.relay so sn L' L'') wo wn root u v →
    NativeExecuteEditLayerOrigin.PublishedDictionary σ p wo wn root u v →
    words = wo + wn →
    ImageWithNoLetter ops arenas D H (top + words) U
      (Function.update rows j (NativeParseLevelsAdvance.repairedRow (rows j) (d.mem 54) p.current.result))
      (Function.update xs j p.current.result)
      (Function.update dones (NativeParseInfo.kind (ops j)) done)
      (Function.update decs j dec) (Function.update names j name) d ∧
    Holds σ p.radix (top + words) (SignatureArena.observe v)

end DynApproxIdx.Main.NativeGoodGlobalParseLayerTransition


