-- Prove2me | Definitions.hex_63.hex_75.Def_DynStrings_Supplement_FusionEditPath
-- name    : DynStrings_Supplement_FusionEditPath
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-04T13:15:56.982983+00:00
-- url     : https://prove2.me/theorems/6375324e-a77c-5723-901e-9ebdcd999a28
-- title:
--   Fusion-tree path replacement and writeback
-- statement:
--   An edit path follows strict-rank routing to the selected leaf and records the write footprint. Parent headers and sibling subtree footprints are disjoint from that write footprint.
-- source:
--   Pătraşcu and Thorup, Dynamic Integer Sets with Optimal Rank, Select, and Predecessor Search, Sections 2 and 3. https://arxiv.org/abs/1408.3045. Dictionary toolkit of Optimal Dynamic Strings in Compressed Space, Appendix A.2.

import Definitions.hex_07.hex_ff.Def_DynStrings_Supplement_FusionSearchTree

namespace DynStrings.Supplement.FusionFields

open FusionTrie

/-- Every block outside the selected update stays unchanged. -/
def FusionHeapFrame {w : ℕ} (writes : Finset ℕ) (before after : Mem w) : Prop :=
  ∀ j ∉ writes, after.heap j = before.heap j

/-- The path consists of the children chosen by strict rank. Off-path
subtrees have read footprints disjoint from the leaf's write set. -/
inductive FusionEditPath {w : ℕ} (m : Mem w) (b x : ℕ) (writes : Finset ℕ)
    (target bound : ℕ) (leafRows : List (ℕ × Val w)) :
    ℕ → ℕ → ℕ → List (ℕ × Val w) → Prop where
  | leaf (old : FusionTreeRep m b target 0 bound leafRows) (fits : x ≤ bound) :
      FusionEditPath m b x writes target bound leafRows target 0 bound leafRows
  | branch {entry addr dataAddr upper height : ℕ} {fences : List ℕ}
      {children : List (ℕ × List (ℕ × Val w))}
      (desc : FusionTreeDescriptor m entry addr dataAddr true)
      (node : FusionSearchNode m addr dataAddr fences (children.map fun c => .ptr c.1))
      (lastFence : fences.getLast? = some upper)
      (aligned : children.length = fences.length)
      (enoughChildren : b ≤ children.length)
      (nonempty : ∀ j (hj : j < children.length), 0 < children[j].2.length)
      (ranges : ∀ j (hj : j < children.length), ∀ item ∈ children[j].2,
        item.1 ≤ fences[j]'(aligned ▸ hj) ∧ ∀ l (hl : l < j), fences[l]'(hl.trans (aligned ▸ hj)) < item.1)
      (hEntry : entry ∉ writes) (hHead : addr ∉ writes)
      (hKeyAddr : node.keyAddr ∉ writes) (hData : dataAddr ∉ writes)
      (hit : keyRank fences.toFinset x < children.length)
      (siblings : ∀ j (hj : j < children.length), j ≠ keyRank fences.toFinset x →
        ∃ footprint : Finset ℕ, Disjoint footprint writes ∧
          ∀ n : Mem w, (∀ a ∈ footprint, n.heap a = m.heap a) →
            FusionTreeRep n b children[j].1 height (fences[j]'(aligned ▸ hj)) children[j].2)
      (child :
        let i := keyRank fences.toFinset x
        FusionEditPath m b x writes target bound leafRows
          children[i].1 height (fences[i]'(aligned ▸ hit)) children[i].2) :
      FusionEditPath m b x writes target bound leafRows entry (height + 1) upper (children.flatMap Prod.snd)

end DynStrings.Supplement.FusionFields


