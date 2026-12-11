-- Prove2me | Definitions.hex_24.hex_2f.Def_DynApproxIdx_Main_NativeFaithfulPublishedPatchRows
-- name    : DynApproxIdx_Main_NativeFaithfulPublishedPatchRows
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T14:54:09.658983+00:00
-- url     : https://prove2.me/theorems/242f34a5-a570-5d3f-a54b-e786a2d5bbd6
-- title:
--   Faithful rows from a published patch window
-- statement:
--   A published run-compression or half-compression window produces faithful replacement rows when the incoming vocabulary is modeled and duplicate-free, its IDs spell the window text, retained boundary IDs match their rows, and the published vocabulary widths and sampled side flags agree with the extended names.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing; faithful dictionary rows after a serialized patch window.

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair
import Definitions.hex_8b.hex_f4.Def_DynApproxIdx_Main_NativeFaithfulPatchEmissionRows

namespace DynApproxIdx.Main.NativeFaithfulPublishedPatchRows
open DynBrooks RangeTree.RAM NativePatchWindowLoad NativeExecutePatchPair NativePatchEmission NativeFaithfulEntries NativeReplacementTree
open NumericParsePass NativeNumericFormation NativeRunBoundaries OrderedNameTable NativeFaithfulExtend

/-- A published patch window contains enough semantic data to certify every replacement row,
provided its output width plane and sampled side plane match the extended vocabulary. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B top words start root : ℕ) (e : Edges) (x : WindowData) (which : Window)
    (w : ℕ → ℕ) (side : ℕ → Bool) (t : Table) (L L' : List ParseSymbol) (g : NatState) (c : Config bits),
    models t L → L.Nodup → spells L x.ids x.text →
    edgeMatches L e.lower e.left → edgeMatches L e.upper e.right →
    (e.mode = Pass.pairs → ∀ i z, L[i]? = some z → (side i = true ↔ z ∈ e.side)) →
    Published σ B top words start root e x which w side t L L' g c →
    (∀ i z, L'[i]? = some z → w i = z.spell.length) →
    (∀ i, i < L'.length → (side i = true ↔ NativeParseInfo.flag (op e.mode e.side) (vocDec L' i) = 1)) →
    ∀ r ∈ namedRows t (x.rows e side),
      leafOK (op e.mode e.side) (vocDec L') (vocName L') (NativeReplacementTree.entry w side r)
end DynApproxIdx.Main.NativeFaithfulPublishedPatchRows


