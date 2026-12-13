-- Prove2me | Definitions.hex_30.hex_4a.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryImage
-- name    : DynApproxIdx_Main_NativeGoodGlobalDictionaryImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T07:04:44.699375+00:00
-- url     : https://prove2.me/theorems/304a6451-4e24-5edb-b956-e037c3d9d844
-- title:
--   The persistent global dictionary invariant has a valid initialization and edit step
-- statement:
--   The global dictionary begins at the null header root with the initial allocation cursor, and every completed origin-aware edit installs its successor dictionary at the new header root and cursor. In both states the table is modeled by its vocabulary, is correctly placed in the signature arena, and has no reachable record below address 160.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Persistent global name-table invariant used in the proof of Theorem 1.1.

import Definitions.hex_a8.hex_be.Def_DynApproxIdx_Main_NativeGoodGlobalDictionarySeed
import Definitions.hex_a1.hex_cc.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryEditTransition

namespace DynApproxIdx.Main.NativeGoodGlobalDictionaryImage
open FixedScaleController NumericParsePass OrderedNameTable SignatureArena SignatureProvenance
open NativeExecuteEditLayer NativeExecuteEditLayerOrigin TemporarySideJournal RangeTree.RAM

/-- Persistent invariant for the actual global name dictionary: its cursor and root are
the header fields, its table is modeled by a vocabulary, and every reachable record is
at least address 160. -/
def Holds (σ B top : ℕ) (s : NatState) : Prop :=
  160 ≤ top ∧ s.mem (FixedScaleController.header + 8) = top ∧
  ∃ (dictionary : Table) (vocabulary : List ParseSymbol),
    optionPlaced B (RangeTree.RAM.cap σ) top s (FixedScaleController.header + 9) dictionary ∧
    models dictionary vocabulary ∧
    ∀ i ∈ SignatureProvenance.optional s (FixedScaleController.header + 9) dictionary, 160 ≤ i

def SeedSpec : Prop :=
  ∀ (w b power k scale σ : ℕ) (z : DynBrooks.Config w),
    FixedScaleController.Initialized b power k scale
      (FixedScaleController.observe (DynApproxIdx.Main.initConfig w [k, scale]))
      (FixedScaleController.observe z) →
    Holds σ (FixedScaleController.arenaSize b power scale)
      (FixedScaleController.firstSource b scale) (FixedScaleController.observe z)

def StepSpec : Prop :=
  ∀ {bits : ℕ} (σ : ℕ) (p : NativeExecuteEditLayer.Plan)
    (wo wn root so sn : ℕ) (L' L'' : List ParseSymbol)
    (u v : DynBrooks.Config bits),
    Holds σ p.radix p.current.top (SignatureArena.observe u) →
    (∃ vocabulary : List ParseSymbol,
      SignatureArena.optionPlaced p.radix (RangeTree.RAM.cap σ) p.current.top
        (SignatureArena.observe u) (FixedScaleController.header + 9) p.dictionary ∧
      NumericParsePass.models p.dictionary vocabulary ∧
      (∀ i ∈ SignatureProvenance.optional (SignatureArena.observe u)
        (FixedScaleController.header + 9) p.dictionary, 160 ≤ i)) →
    p.root = (SignatureArena.observe u).mem (FixedScaleController.header + 9) →
    NativeExecuteEditLayer.Emitted p (p.relay so sn L' L'') wo wn root u v →
    NativeExecuteEditLayerOrigin.PublishedDictionary σ p wo wn root u v →
    Holds σ p.radix (p.current.top + wo + wn) (SignatureArena.observe v)

def Spec : Prop := SeedSpec ∧ StepSpec

end DynApproxIdx.Main.NativeGoodGlobalDictionaryImage


