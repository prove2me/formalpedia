-- Prove2me | Definitions.hex_ef.hex_64.Def_DynApproxIdx_Main_NativeScheduledPairedChargeEnvelopeFromSizes
-- name    : DynApproxIdx_Main_NativeScheduledPairedChargeEnvelopeFromSizes
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T02:00:33.244717+00:00
-- url     : https://prove2.me/theorems/ef641de3-b7e5-5c5b-9135-164445c90878
-- title:
--   Paired schedule charge without new-side readiness
-- statement:
--   The hierarchy-wide paired charge envelope follows from old-side readiness, old-side publication, the level transition, and an explicit bound on each scheduled new window's row count. The theorem does not assume new-side readiness or the capacity inequality it supports.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from old publication count and charge lemmas, plus explicit per-level size bounds for the dynamic approximate text index.

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair

namespace DynApproxIdx.Main.NativeScheduledPairedChargeEnvelopeFromSizes
open NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch NumericParsePass

/-- A paired hierarchy charge bound from old-side readiness plus explicit scheduled row
sizes. It does not assume new-side readiness or capacity. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B top root H M rawOld rawNew : ℕ)
    (e : ℕ → Edges) (x y : ℕ → WindowData)
    (w : ℕ → ℕ → ℕ) (side : ℕ → ℕ → Bool)
    (t : ℕ → OrderedNameTable.Table) (L : ℕ → List ParseSymbol)
    (c : ℕ → DynBrooks.Config bits) (words start root' : ℕ → ℕ)
    (L' : ℕ → List ParseSymbol) (g : ℕ → RangeTree.RAM.NatState)
    (d : ℕ → DynBrooks.Config bits),
    (∀ j, j < H → Ready σ B top root .old (e j) (x j) (w j) (side j) (t j) (L j) (c j)) →
    (∀ j, j < H → Published σ B top (words j) (start j) (root' j) (e j) (x j) .old
      (w j) (side j) (t j) (L j) (L' j) (g j) (d j)) →
    (∀ j, j+1 < H → t (j+1) = (pack (t j) ((x j).rows (e j) (side j))).2) →
    (∀ j, j < H → (x j).text.length ≤ rawOld+2*j) →
    (∀ j, j < H → (y j).size (e j) ≤ rawNew+2*j+2) →
    (∀ j, j < H → (e j).lower.toList.length ≤ 1 ∧ (e j).upper.toList.length ≤ 1) →
    let M := OrderedNameTable.count (t 0) + H*(rawOld+2*H+2) + rawOld+rawNew+4*H+4
    Finset.sum (Finset.range H) (fun j =>
      wordCharge (OrderedNameTable.count (t j)+(x j).size (e j))*(x j).size (e j) +
      wordCharge (OrderedNameTable.count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j)) ≤
        wordCharge M*(H*(rawOld+rawNew+4*H+4))

end DynApproxIdx.Main.NativeScheduledPairedChargeEnvelopeFromSizes


