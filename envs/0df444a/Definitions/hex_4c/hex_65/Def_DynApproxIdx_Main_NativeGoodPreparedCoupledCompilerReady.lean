-- Prove2me | Definitions.hex_4c.hex_65.Def_DynApproxIdx_Main_NativeGoodPreparedCoupledCompilerReady
-- name    : DynApproxIdx_Main_NativeGoodPreparedCoupledCompilerReady
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T08:50:17.599739+00:00
-- url     : https://prove2.me/theorems/4c6510f1-4897-5104-b4a3-b54af577ac29
-- title:
--   Couple parse-image preservation with prepared global-dictionary readiness
-- statement:
--   Suppose a parse hierarchy and a distinct global name dictionary satisfy their persistent invariants at an edit state. If the compiler plan uses that global dictionary and ordinary old/new patch-window readiness is available after buffer preparation, then the parse image and dictionary image are preserved at every prepared state and the origin-aware compiler readiness callback is obtained there.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal composition lemma for DynApproxIdx.Main.theorem_1_1, combining the accepted prepared parse/dictionary buffer frame with the accepted global-dictionary compiler readiness constructor.

import Definitions.hex_a3.hex_7f.Def_DynApproxIdx_Main_NativeGoodPreparedParseAndDictionaryBufferImage
import Definitions.hex_57.hex_96.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryPreparedReady

namespace DynApproxIdx.Main.NativeGoodPreparedCoupledCompilerReady
open NativeGoodPreparedParseAndDictionaryBufferImage NativeGoodGlobalDictionaryPreparedReady
open NativeGoodGlobalDictionaryImage NativeParseLevelsNoLetter NativeExecuteEditLayer
open NativeExecutePatchPair NativeParseLevelsCompilerScheduleReadyNoLetter
open NativePrepareEditPatchBuffers NativeNumericFormation NativeMeasuredSplice
open FixedScaleController DirectoryParseRepair OrderedNameTable DualPatchFringes
open SignatureArena SignatureProvenance RangeTree.RAM Classical
open NativeParseLevels (arenaAt)
open MeasuredSpliceCompanion (base)

/-- A single edit-buffer preparation preserves both persistent images and supplies the
compiler's origin-aware callback, once ordinary old/new window readiness is established. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B D H U top : ℕ) (ops : ℕ → FragmentPass)
    (arenas : Pass → Arena) (rows : ℕ → PassRow) (xs : ℕ → OrderedNameTable.Table)
    (dones : Pass → Finset ℕ) (decs : ℕ → ℕ → ParseSymbol)
    (names : ℕ → ParseSymbol → ℕ) (s : NatState)
    (p : NativeExecuteEditLayer.Plan) (v : DynBrooks.Config bits)
    (op : FragmentPass) (i bo bn : ℕ) (before after : List ℕ)
    (width : ℕ → ℕ) (side : ℕ → Bool),
    NativeParseLevelsNoLetter.ImageWithNoLetter ops arenas D H top U rows xs dones decs names s →
    (∀ mo, DirectoryParseRepair.highReady (DirectoryParseRepair.minSource D H) (dones mo)) →
    (∃ (dictionary : OrderedNameTable.Table) (vocabulary : List ParseSymbol),
      (160 ≤ top ∧ s.mem (header + 8) = top ∧
        optionPlaced B (RangeTree.RAM.cap σ) top s (header + 9) dictionary ∧
        NumericParsePass.models dictionary vocabulary ∧
        (∀ i ∈ SignatureProvenance.optional s (header + 9) dictionary, 160 ≤ i)) ∧
      p.dictionary = dictionary ∧ p.vocabulary = vocabulary) →
    s = TemporarySideJournal.observe v →
    p.radix = B → p.current.top = top → p.current.original = xs 0 →
    p.decode = decs 0 → p.name = names 0 →
    p.op = op → p.current.U = U → p.current.cut = i →
    p.oldMiddle = bo → p.newMiddle = bn → p.before = before → p.after = after →
    p.current.widths = width → p.current.sides = side →
    160 ≤ D → 160 ≤ U → top ≤ U →
    (∀ l < H, ∀ q < (arenaAt ops arenas l).limit, ∀ k < 32,
      U ≤ base (arenaAt ops arenas l).C q + k ∧
      base (arenaAt ops arenas l).C q + k < scratch U + 26) →
    scratch U + 67 ≤ bo - 3 → scratch U + 67 ≤ bn - 3 →
    (∀ (z : DynBrooks.Config bits), NativePrepareEditPatchBuffers.Result op U i bo bn (xs 0) (decs 0) (names 0)
      before after width side (TemporarySideJournal.observe v) (TemporarySideJournal.observe z) →
      NativeExecutePatchPair.Ready σ B top p.root .old p.edges p.left width side p.dictionary
        p.vocabulary z ∧
      NativeExecutePatchPair.ReadyAfterOld σ B top p.edges p.left p.right width side p.dictionary
        p.vocabulary z) →
    p.root = s.mem (header + 9) →
    ∀ (z : DynBrooks.Config bits), NativePrepareEditPatchBuffers.Result op U i bo bn (xs 0) (decs 0) (names 0)
      before after width side (TemporarySideJournal.observe v) (TemporarySideJournal.observe z) →
      (NativeParseLevelsNoLetter.ImageWithNoLetter ops arenas D H top U rows xs dones decs names
        (TemporarySideJournal.observe z) ∧
       NativeGoodGlobalDictionaryImage.Holds σ B top (TemporarySideJournal.observe z)) ∧
      NativeParseLevelsCompilerScheduleReadyNoLetter.PreparedReady σ p v z

end DynApproxIdx.Main.NativeGoodPreparedCoupledCompilerReady


