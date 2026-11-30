-- Prove2me | solution 1 for FD1D.TreeSymmetry.concrete_kernel_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:11:36.573113+00:00
-- url     : https://prove2.me/submissions/5b50e445-8f59-44b6-a964-8f09e3a384df

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Theorems.hex_c2.hex_f1.Thm_FD1D_TreeSymmetry_concrete_kernel_equivariant_withGap

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.TreeSymmetry
open LocalHazard
namespace FD1D.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (HierarchicalDynamics.kernel (L := L) (m := m) a ha hm).Equivariant
      (inventorySwap hdL v) :=
  concrete_kernel_equivariant_withGap
    v (L - (d + 1)) (by omega) a ha hm
end FD1D.TreeSymmetry
