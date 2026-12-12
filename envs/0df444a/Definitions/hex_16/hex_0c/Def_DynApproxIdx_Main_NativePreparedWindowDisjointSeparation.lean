-- Prove2me | Definitions.hex_16.hex_0c.Def_DynApproxIdx_Main_NativePreparedWindowDisjointSeparation
-- name    : DynApproxIdx_Main_NativePreparedWindowDisjointSeparation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T22:22:07.304783+00:00
-- url     : https://prove2.me/theorems/160cdf5e-07f1-58ad-9068-007eb56fb03e
-- title:
--   Disjoint prepared patch windows are ordered as full source bands
-- statement:
--   When each edge context contains at most one fragment, disjoint active windows imply that the old source band lies wholly before the new band or the new band lies wholly before the old source. This geometric ordering is what allows one patch side to run without overwriting the other side's prepared source.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_ab.hex_d6.Def_DynApproxIdx_Main_DualPatchFringes

namespace DynApproxIdx.Main.NativePreparedWindowDisjointSeparation
open NativeRunBoundaries DualPatchFringes

/-- Disjoint active windows with one-fragment boundary contexts are ordered as full source
bands, not just as their center pointers. -/
def Spec : Prop :=
  ∀ (oldMid newMid oldCount newCount : ℕ) (lower upper : Edge),
    3 ≤ oldMid → 3 ≤ newMid → lower.toList.length ≤ 1 → upper.toList.length ≤ 1 →
    (∀ z, active oldMid oldCount z → ¬ active newMid newCount z) →
    (oldMid + 3 * oldCount + 3 * upper.toList.length ≤ newMid - 3 * lower.toList.length ∨
      newMid + 3 * newCount + 3 * upper.toList.length ≤ oldMid - 3 * lower.toList.length)

end DynApproxIdx.Main.NativePreparedWindowDisjointSeparation


