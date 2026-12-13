-- Prove2me | Definitions.hex_6e.hex_44.Def_DynApproxIdx_Main_NativeGoodScheduledUniversalReadyAfterOldNoSeparation
-- name    : DynApproxIdx_Main_NativeGoodScheduledUniversalReadyAfterOldNoSeparation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T11:26:25.637477+00:00
-- url     : https://prove2.me/theorems/6e443f2b-40a1-50d8-8e00-2f916d06c96e
-- title:
--   Uniform scheduled readiness follows from physical facts without an overlap premise
-- statement:
--   For each scheduled old publication and frame, assume the new side supplies its loader input, spelling and edge semantics, handle widths, and side-plane facts. The schedule's phase-adjusted bank geometry makes the new source follow the old window limit. These data therefore imply the paired executor's universal ReadyAfterOld condition without a separate overlap callback.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Old/new compiler window readiness lemma for Theorem 1.1.

import Definitions.hex_4b.hex_d4.Def_DynApproxIdx_Main_NativeGoodScheduledOldStartCapacity
import Definitions.hex_a5.hex_82.Def_DynApproxIdx_Main_NativeGoodScheduledReadyAfterOld

namespace DynApproxIdx.Main.NativeGoodScheduledUniversalReadyAfterOldNoSeparation
open NativeGoodScheduledOldStartCapacity NativeGoodScheduledReadyAfterOld
open NativeExecuteEditLayer NativeExecutePatchPair NativePatchWindowLoad
open NativeGoodFallbackPatchBankWindow FixedScaleController NativeRunBoundaries
open NativeEnterRejectedMode
open NativeNumericBatch OrderedNameTable NumericParsePass SignatureArena RangeTree.RAM
open NativeNumericFormation NativeInternedParsePass DynBrooks
open NativeExecutePatchPair
open NativePatchEmission

/-- A concrete plan-family callback plus a uniform published-start capacity bound yields the
universal old-publication callback required by the paired executor. -/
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
      (p j).radix = B ∧ (p j).newMiddle = NativeEnterRejectedMode.middle fallbackU ∧
      (p j).edges.lower.toList.length ≤ 1) →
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
          (side j i = true ↔ a ∈ (p j).edges.side))) →
    ∀ j, j < H → NativeExecutePatchPair.ReadyAfterOld σ B top (e j) (x j) (y j)
      (w j) (side j) (t j) (L j) (c j)

end DynApproxIdx.Main.NativeGoodScheduledUniversalReadyAfterOldNoSeparation


