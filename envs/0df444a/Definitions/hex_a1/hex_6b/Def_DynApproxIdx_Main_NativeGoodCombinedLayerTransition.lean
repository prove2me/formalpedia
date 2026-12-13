-- Prove2me | Definitions.hex_a1.hex_6b.Def_DynApproxIdx_Main_NativeGoodCombinedLayerTransition
-- name    : DynApproxIdx_Main_NativeGoodCombinedLayerTransition
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T08:41:36.527438+00:00
-- url     : https://prove2.me/theorems/a16b2c05-a1ed-5583-8e29-99ae27a4e9bd
-- title:
--   A coupled image supports one parse-layer transition
-- statement:
--   The no-letter parse hierarchy and the separate global name dictionary are maintained at the same memory state. Under the concrete output and publication premises for one parse layer, the transition advances both invariants together.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal composition lemma for DynApproxIdx.Main.theorem_1_1, using the accepted one-layer parse/dictionary transition and the coupled persistent image.

import Definitions.hex_c8.hex_01.Def_DynApproxIdx_Main_NativeGoodCombinedTextImage
import Definitions.hex_eb.hex_0e.Def_DynApproxIdx_Main_NativeGoodGlobalParseLayerTransition

namespace DynApproxIdx.Main.NativeGoodCombinedLayerTransition
open NativeGoodCombinedTextImage NativeGoodGlobalParseLayerTransition
open NativeParseLevelsNoLetter NativeGoodGlobalDictionaryImage
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin
open NativeParseLevelsSoundAdvance NativePatchRelay NativePatchEmission
open NativeNumericFormation NativeMeasuredSplice FixedScaleController
open DirectoryParseRepair SignatureProvenance SignatureArena RangeTree.RAM
open Classical

/-- A parse-layer transition can be invoked directly from the coupled persistent image. This
packages the no-letter parse hierarchy and the distinct global name dictionary at one state. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (sc M X E N C D H U σ B : ℕ)
    (ops : ℕ → FragmentPass) (arenas : Pass → Arena)
    (es : List Op) (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec bits)
    (parseTop : ℕ) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s d : NatState)
    (j words : ℕ) (p : NativeExecuteEditLayer.Plan) (done : Finset ℕ)
    (dec : ℕ → ParseSymbol) (name : ParseSymbol → ℕ)
    (wo wn root so sn : ℕ) (L' L'' : List ParseSymbol)
    (u v : DynBrooks.Config bits),
    NativeGoodCombinedTextImage.Image bits sc M X E N C D H U σ B ops arenas es ts coins m →
    NativeGoodPairedImage.state m = s →
    NativeParseLevelsNoLetter.ImageWithNoLetter ops arenas D H parseTop U rows xs dones decs names
      (NativeGoodPairedImage.state m) →
    SignatureArena.observe u = NativeGoodPairedImage.state m →
    SignatureArena.observe v = d →
    p.radix = B →
    (∃ dictionaryTop, NativeGoodGlobalDictionaryImage.Holds σ B dictionaryTop
      (NativeGoodPairedImage.state m) ∧ p.current.top = dictionaryTop) →
    j < H → NativeParseLevelsKeep.Separated ops arenas H →
    (∀ mo, DirectoryParseRepair.highReady (DirectoryParseRepair.minSource D H) (dones mo)) →
    parseTop + words ≤ U → p.current.top = parseTop → p.current.original = xs j →
    DirectoryParseRepair.Output (NativeParseInfo.kind (ops j))
      (NativeParseLevels.arenaAt ops arenas j) j H D parseTop words (rows j)
      p.current.result (NativeParseLevels.doneAt ops dones j) done s d →
    (∀ t ∈ p.current.result,
      PreparedParseContexts.faithful (ops j) dec name (SignatureArena.encode t)) →
    optionPlaced p.radix (RangeTree.RAM.cap σ) p.current.top s (header + 9) p.dictionary ∧
    NumericParsePass.models p.dictionary p.vocabulary ∧
    (∀ i ∈ SignatureProvenance.optional s (header + 9) p.dictionary, 160 ≤ i) →
    p.root = s.mem (header + 9) →
    NativeExecuteEditLayer.Emitted p (p.relay so sn L' L'') wo wn root u v →
    NativeExecuteEditLayerOrigin.PublishedDictionary σ p wo wn root u v →
    words = wo + wn →
    NativeParseLevelsNoLetter.ImageWithNoLetter ops arenas D H (parseTop + words) U
      (Function.update rows j (NativeParseLevelsAdvance.repairedRow (rows j) (d.mem 54) p.current.result))
      (Function.update xs j p.current.result)
      (Function.update dones (NativeParseInfo.kind (ops j)) done)
      (Function.update decs j dec) (Function.update names j name) d ∧
    NativeGoodGlobalDictionaryImage.Holds σ p.radix (p.current.top + wo + wn) d

end DynApproxIdx.Main.NativeGoodCombinedLayerTransition


