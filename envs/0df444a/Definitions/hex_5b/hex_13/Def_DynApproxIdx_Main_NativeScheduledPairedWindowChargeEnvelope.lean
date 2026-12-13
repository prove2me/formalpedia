-- Prove2me | Definitions.hex_5b.hex_13.Def_DynApproxIdx_Main_NativeScheduledPairedWindowChargeEnvelope
-- name    : DynApproxIdx_Main_NativeScheduledPairedWindowChargeEnvelope
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T23:18:45.745244+00:00
-- url     : https://prove2.me/theorems/5b13a2ce-3c8b-5095-a729-fe47bb259ed8
-- title:
--   Scheduled hierarchy-wide table-charge envelope
-- statement:
--   If each level's table is the preceding level's old-side published table and its old and new windows satisfy the linear schedule bounds, then the total old and new batch charge across the hierarchy is bounded using an explicit uniform table-count parameter.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Combines the accepted levelwise schedule, ready-window size, old-publication count growth, and paired charge envelope results.

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair

namespace DynApproxIdx.Main.NativeScheduledPairedWindowChargeEnvelope
open NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch NumericParsePass

/-- The accepted linear patch schedule and the level-to-level table transition give a uniform
table-count parameter, so the paired charge has one explicit hierarchy-wide bound. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B top root H rawOld rawNew : ℕ)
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
    (∀ j, j+1 < H → t (j+1) = (pack (t j) ((x j).rows (e j) (side j))).2) →
    (∀ j, j < H → (x j).text.length ≤ rawOld + 2*j) →
    (∀ j, j < H → (y j).text.length ≤ rawNew + 2*j) →
    (∀ j, j < H → (e j).lower.toList.length ≤ 1 ∧ (e j).upper.toList.length ≤ 1) →
    let M := OrderedNameTable.count (t 0) + H*(rawOld + 2*H + 2) + rawOld + rawNew + 4*H + 4
    Finset.sum (Finset.range H) (fun j =>
      wordCharge (OrderedNameTable.count (t j) + (x j).size (e j)) * (x j).size (e j) +
      wordCharge (OrderedNameTable.count (pack (t j) ((x j).rows (e j) (side j))).2 + (y j).size (e j)) * (y j).size (e j)) ≤
        wordCharge M * (H * (rawOld + rawNew + 4*H + 4))

end DynApproxIdx.Main.NativeScheduledPairedWindowChargeEnvelope


