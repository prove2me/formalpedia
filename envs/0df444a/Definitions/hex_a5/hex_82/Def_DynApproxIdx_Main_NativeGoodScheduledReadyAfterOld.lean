-- Prove2me | Definitions.hex_a5.hex_82.Def_DynApproxIdx_Main_NativeGoodScheduledReadyAfterOld
-- name    : DynApproxIdx_Main_NativeGoodScheduledReadyAfterOld
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T09:00:11.368467+00:00
-- url     : https://prove2.me/theorems/a5822c98-e42f-5491-867f-c417b7b9b639
-- title:
--   Old publication supplies the new dictionary model for scheduled readiness
-- statement:
--   For a two-window patch execution, suppose every old publication and its memory frame are followed by a physically valid new-window loader input, the new window has the required text and edge semantics, and its capacity and separation bounds hold. Then the ordinary ReadyAfterOld callback follows. The model of the packed new dictionary is inherited directly from the old publication.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Formal callback lemma for the patch-pair compiler used in DynApproxIdx.Main.theorem_1_1.

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair

namespace DynApproxIdx.Main.NativeGoodScheduledReadyAfterOld
open NativeExecutePatchPair NativePatchWindowLoad SignatureArena RangeTree.RAM
open DynBrooks NativeNumericBatch OrderedNameTable NumericParsePass NativeNumericFormation
open NativeInternedParsePass
open NativeRunBoundaries
open NativePatchEmission

/-- The old publication supplies the new dictionary's model automatically. Thus, once the
scheduled new window has its physical input and semantic/window bounds, it gives the ordinary
ReadyAfterOld callback needed by the two-window executor. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B top : ℕ) (e : Edges) (x y : WindowData)
    (w : ℕ → ℕ) (side : ℕ → Bool) (t : Table) (L : List ParseSymbol)
    (before : Config bits),
    (∀ (words start root' : ℕ) (L' : List ParseSymbol) (g : NatState)
      (d : Config bits),
      Published σ B top words start root' e x .old w side t L L' g d →
      WindowFrame .old top words start x.limit before d →
      let t' := (pack t (x.rows e side)).2
      157 < y.source ∧ 157 < top + words ∧
      NativePatchWindowLoad.Input (RangeTree.RAM.cap σ) B (top + words) y.limit y.middle
        y.source root' .new w side e.mode e.lower e.upper y.ids t' (SignatureArena.observe d) ∧
      spells L' y.ids y.text ∧ edgeMatches L' e.lower e.left ∧ edgeMatches L' e.upper e.right ∧
      (∀ i a, L'[i]? = some a → w i = a.spell.length) ∧
      (e.mode = Pass.pairs → ∀ i a, L'[i]? = some a → (side i = true ↔ a ∈ e.side)) ∧
      top + words + wordCharge (count t' + y.size e) * y.size e ≤ start ∧
      (x.limit ≤ y.source ∨ y.limit ≤ start)) →
    ReadyAfterOld σ B top e x y w side t L before

end DynApproxIdx.Main.NativeGoodScheduledReadyAfterOld


