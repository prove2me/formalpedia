-- Prove2me | Definitions.hex_88.hex_c0.Def_DynApproxIdx_Main_NativeGoodScheduledConcreteReadyAfterOld
-- name    : DynApproxIdx_Main_NativeGoodScheduledConcreteReadyAfterOld
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T10:16:30.292573+00:00
-- url     : https://prove2.me/theorems/88c004e3-0920-597e-a0e9-453d30637d56
-- title:
--   The scheduled emitted new window is ready after the old table publication
-- statement:
--   For a phase-adjusted scheduled edit layer, if the emitted plan matches its old and new window data and the new-window loader and semantic checks hold after the old publication, then the new window is ready in the published packed table. The already-proved old-start capacity bound also leaves room for the scheduled new compiler charge, with the bank separation guarantee.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Old/new compiler window readiness lemma for Theorem 1.1.

import Definitions.hex_4b.hex_d4.Def_DynApproxIdx_Main_NativeGoodScheduledOldStartCapacity
import Definitions.hex_a5.hex_82.Def_DynApproxIdx_Main_NativeGoodScheduledReadyAfterOld

namespace DynApproxIdx.Main.NativeGoodScheduledConcreteReadyAfterOld
open NativeGoodScheduledOldStartCapacity NativeGoodScheduledReadyAfterOld
open NativeExecuteEditLayer NativeExecutePatchPair NativePatchWindowLoad
open NativeGoodFallbackPatchBankWindow FixedScaleController NativeRunBoundaries
open NativeNumericBatch OrderedNameTable NumericParsePass SignatureArena RangeTree.RAM
open NativeNumericFormation NativeInternedParsePass DynBrooks
open NativeExecutePatchPair
open NativePatchEmission

/-- A concrete plan-family callback that supplies the new loader input and semantic checks,
combined with the proved old-array capacity, yields the ordinary paired-executor callback. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (b s power σ B top root H rawOld rawNew fallbackU : ℕ)
    (e : ℕ → Edges) (x y : ℕ → WindowData)
    (w : ℕ → ℕ → ℕ) (side : ℕ → ℕ → Bool)
    (t : ℕ → OrderedNameTable.Table) (L : ℕ → List ParseSymbol)
    (c : ℕ → DynBrooks.Config bits) (words start root' : ℕ → ℕ)
    (L' : ℕ → List ParseSymbol) (g : ℕ → NatState) (d : ℕ → DynBrooks.Config bits)
    (p : ℕ → Plan),
    2 ≤ s → count (t 0) ≤ 8*s → 1 ≤ power → rawOld+rawNew ≤ 1 →
    H ≤ 6*(b+16)*s → 10*b+100 ≤ power →
    arenaSize b power s+1 ≤ fallbackU →
    (∀ j, j < H → top+words j ≤ arenaSize b power s) →
    (∀ j, j < H → Ready σ B top root .old (e j) (x j) (w j) (side j) (t j) (L j) (c j)) →
    (∀ j, j < H → Published σ B top (words j) (start j) (root' j) (e j) (x j) .old
      (w j) (side j) (t j) (L j) (L' j) (g j) (d j)) →
    (∀ j, j+1 < H → t (j+1) = (pack (t j) ((x j).rows (e j) (side j))).2) →
    (∀ j, j < H → (x j).text.length ≤ rawOld+2*j) →
    (∀ j, j < H → (y j).size (e j) ≤ rawNew+2*j+2) →
    (∀ j, j < H → (e j).lower.toList.length ≤ 1 ∧ (e j).upper.toList.length ≤ 1) →
    (∀ j, j < H → e j = (p j).edges ∧ x j = (p j).left ∧ y j = (p j).right ∧
      (p j).current.U = arenaSize b power s ∧ (p j).current.pass = j ∧
      (p j).bank = NativeGoodFallbackPatchBankWindow.bank (arenaSize b power s) fallbackU j ∧
      (p j).radix = B) →
    (∀ j, j < H → ∀ words' start' root'' L'' g' d',
        Published σ B top words' start' root'' (e j) (x j) .old
          (w j) (side j) (t j) (L j) L'' g' d' →
        WindowFrame .old top words' start' ((p j).left.limit) (c j) d' →
        157 < (p j).right.source ∧ 157 < top+words' ∧
        NativePatchWindowLoad.Input (RangeTree.RAM.cap σ) (p j).radix (top+words') (p j).right.limit
          (p j).newMiddle (p j).right.source root'' .new (w j) (side j) (p j).edges.mode
          (p j).edges.lower (p j).edges.upper (p j).after
          (pack (t j) ((x j).rows (e j) (side j))).2 (SignatureArena.observe d') ∧
        spells L'' (p j).right.ids (p j).right.text ∧
        edgeMatches L'' (p j).edges.lower (p j).edges.left ∧
        edgeMatches L'' (p j).edges.upper (p j).edges.right ∧
        (∀ i a, L''[i]? = some a → w j i = a.spell.length) ∧
        ((p j).edges.mode = Pass.pairs → ∀ i a, L''[i]? = some a →
          (side j i = true ↔ a ∈ (p j).edges.side)) ∧
        ((p j).left.limit ≤ (p j).right.source ∨ (p j).right.limit ≤ start')) →
    ∀ j, j < H →
      WindowFrame .old top (words j) (start j) ((p j).left.limit) (c j) (d j) →
      NativeExecutePatchPair.Ready σ B (top+words j) (root' j) .new (e j) (y j)
        (w j) (side j) ((pack (t j) ((x j).rows (e j) (side j))).2) (L' j) (d j) ∧
      top+words j+wordCharge
        (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j)
        ≤ start j ∧ ((x j).limit ≤ (y j).source ∨ (y j).limit ≤ start j)

end DynApproxIdx.Main.NativeGoodScheduledConcreteReadyAfterOld


