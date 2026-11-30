-- Prove2me | solution 1 for FD1D.V5.TreeSymmetry.kernel_equivariant_withGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:54:32.555259+00:00
-- url     : https://prove2.me/submissions/60d1b990-7d72-48e9-aa7a-edda8ba1bfb3

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Theorems.hex_ef.hex_9c.Thm_FD1D_V5_TreeSymmetry_kernel_equivariant_subtreeSwap

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}
namespace FD1D.V5.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (v : DyadicNode d) (r : ℕ)
    (hlevel : (d + 1) + r = L)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (Dynamics.kernel (L := L) (m := m) a ha hm).Equivariant
      (inventorySwapWithGap v r hlevel) := by
  subst L
  exact kernel_equivariant_subtreeSwap v a ha hm
end FD1D.V5.TreeSymmetry
