-- Prove2me | Definitions.hex_4d.hex_ce.Def_DynApproxIdx_Main_NativePairedWindowChargeEnvelope
-- name    : DynApproxIdx_Main_NativePairedWindowChargeEnvelope
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T23:12:55.025378+00:00
-- url     : https://prove2.me/theorems/4dce4ea5-2dda-5d72-911e-fe2331ff177d
-- title:
--   Total old and new parse-window name charge
-- statement:
--   If the original table count plus both patch-window sizes is bounded uniformly by M, and each scheduled side grows by at most two tokens per level, then the total old-side and post-publication new-side name charge over H levels is at most the batch charge at M times H times the combined initial edit length and four H plus four.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Combines the accepted old-publication count and charge lemmas, the ready-window size lemma, and the per-level patch schedule bounds.

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair

namespace DynApproxIdx.Main.NativePairedWindowChargeEnvelope
open NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch NumericParsePass

/-- Bound the total old-side and post-publication new-side name charge across levels. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B top root H M rawOld rawNew : ℕ)
    (e : ℕ → Edges) (x y : ℕ → WindowData)
    (w : ℕ → ℕ → ℕ) (side : ℕ → ℕ → Bool)
    (t : ℕ → OrderedNameTable.Table) (L : ℕ → List ParseSymbol)
    (c : ℕ → DynBrooks.Config bits) (words start root' : ℕ → ℕ)
    (L' : ℕ → List ParseSymbol) (g : ℕ → RangeTree.RAM.NatState)
    (d : ℕ → DynBrooks.Config bits),
    (∀ j, j < H → Ready σ B top root .old (e j) (x j) (w j) (side j) (t j) (L j) (c j)) →
    (∀ j, j < H → Ready σ B top root .new (e j) (y j) (w j) (side j) (t j) (L j) (c j)) →
    (∀ j, j < H → Published σ B top (words j) (start j) (root' j) (e j) (x j) .old
      (w j) (side j) (t j) (L j) (L' j) (g j) (d j)) →
    (∀ j, j < H → (x j).text.length ≤ rawOld + 2*j) →
    (∀ j, j < H → (y j).text.length ≤ rawNew + 2*j) →
    (∀ j, j < H → (e j).lower.toList.length ≤ 1 ∧ (e j).upper.toList.length ≤ 1) →
    (∀ j, j < H → OrderedNameTable.count (t j) + (x j).size (e j) + (y j).size (e j) ≤ M) →
    Finset.sum (Finset.range H) (fun j =>
      wordCharge (OrderedNameTable.count (t j) + (x j).size (e j)) * (x j).size (e j) +
      wordCharge (OrderedNameTable.count (pack (t j) ((x j).rows (e j) (side j))).2 + (y j).size (e j)) * (y j).size (e j)) ≤
        wordCharge M * (H * (rawOld + rawNew + 4*H + 4))

end DynApproxIdx.Main.NativePairedWindowChargeEnvelope


