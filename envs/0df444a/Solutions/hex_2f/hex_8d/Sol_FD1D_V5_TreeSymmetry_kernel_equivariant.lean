-- Prove2me | solution 1 for FD1D.V5.TreeSymmetry.kernel_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:01:20.401963+00:00
-- url     : https://prove2.me/submissions/e4ddcd78-def7-46d2-aa66-0cf58fca6d05

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Theorems.hex_21.hex_ca.Thm_FD1D_V5_TreeSymmetry_kernel_equivariant_withGap

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}
namespace FD1D.V5.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m) :
    (Dynamics.kernel (L := L) (m := m) a ha hm).Equivariant
      (inventorySwap hdL v) :=
  kernel_equivariant_withGap
    v (L - (d + 1)) (by omega) a ha hm
end FD1D.V5.TreeSymmetry
