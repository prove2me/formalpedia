-- Prove2me | solution 1 for FD1D.TreeSymmetry.leafSwapWithGap_preserves_otherBlock
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:34:04.795065+00:00
-- url     : https://prove2.me/submissions/10dedc8a-4c54-4e1a-bb1a-84a1dd8295c0

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_e6.hex_69.Thm_FD1D_TreeSymmetry_leafSwap_preserves_otherBlock

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d L : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (u : DyadicNode (d + 1))
    (hleft : u ≠ leftChild v) (hright : u ≠ rightChild v)
    (w : DyadicNode L) :
    leafSwapWithGap v r hlevel w ∈
        leafBlock (show d + 1 ≤ L by omega) u ↔
      w ∈ leafBlock (show d + 1 ≤ L by omega) u := by
  subst L
  exact leafSwap_preserves_otherBlock v u hleft hright w
end FD1D.TreeSymmetry
