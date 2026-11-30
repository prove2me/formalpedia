-- Prove2me | solution 1 for FD1D.TreeSymmetry.stateAggregate_count_aboveSwap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:10:50.370702+00:00
-- url     : https://prove2.me/submissions/2423ba2f-97b1-4d4f-95f7-9bcbd4f79b34

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_e3.hex_57.Thm_FD1D_TreeSymmetry_stateAggregate_count_swapLevel

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d n m : ℕ} (v : DyadicNode d)
    (x : InventoryState (DyadicNode ((d + 1) + n)) m)
    {k : ℕ} (hkd : k ≤ d) (w : DyadicNode k) :
    (stateAggregate (inventoryPerm (subtreeSwap v n) x)).count k w =
      (stateAggregate x).count k w := by
  induction hgap : d - k using Nat.strong_induction_on generalizing k with
  | h gap ih =>
      by_cases hkeq : k = d
      · subst k
        exact stateAggregate_count_swapLevel v w x
      · have hklt : k < d := lt_of_le_of_ne hkd hkeq
        have hkL : k < (d + 1) + n := by omega
        rw [(stateAggregate
              (inventoryPerm (subtreeSwap v n) x)).count_children
              k hkL w,
            (stateAggregate x).count_children k hkL w]
        have hgap' : d - (k + 1) < gap := by omega
        rw [ih (d - (k + 1)) hgap' (k := k + 1) (by omega)
              (leftChild w) rfl,
            ih (d - (k + 1)) hgap' (k := k + 1) (by omega)
              (rightChild w) rfl]
end FD1D.TreeSymmetry
