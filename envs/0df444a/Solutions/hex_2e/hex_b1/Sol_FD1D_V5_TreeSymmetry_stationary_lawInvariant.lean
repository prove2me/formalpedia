-- Prove2me | solution 1 for FD1D.V5.TreeSymmetry.stationary_lawInvariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:08:52.585368+00:00
-- url     : https://prove2.me/submissions/30d96df4-7f71-4130-b85a-b5c35a39c600

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Theorems.hex_2f.hex_8d.Thm_FD1D_V5_TreeSymmetry_kernel_equivariant
import Theorems.hex_9d.hex_7d.Thm_FD1D_HierarchicalDynamics_kernel_irreducible
import Theorems.hex_b6.hex_e8.Thm_FD1D_TreeSymmetry_stationary_lawInvariant_of_irreducible
import Theorems.hex_97.hex_fa.Thm_FD1D_V5_Dynamics_kernel_irreducible


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.TreeSymmetry
noncomputable section
open FD1D.TreeSymmetry
open LocalPolicy
variable {L m : ℕ}
namespace FD1D.V5.TreeSymmetry
theorem _root_.solution
    {d L m : ℕ} (hdL : d < L) (v : DyadicNode d)
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    {μ : FiniteLaw (InventoryState (DyadicNode L) m)}
    (hμ : (Dynamics.kernel (L := L) (m := m) a ha hm).IsStationary μ) :
    FiniteKernel.LawInvariant μ (inventorySwap hdL v) :=
  FD1D.TreeSymmetry.stationary_lawInvariant_of_irreducible
    (Dynamics.kernel_irreducible a ha hm)
    (kernel_equivariant hdL v a ha hm) hμ
end FD1D.V5.TreeSymmetry
