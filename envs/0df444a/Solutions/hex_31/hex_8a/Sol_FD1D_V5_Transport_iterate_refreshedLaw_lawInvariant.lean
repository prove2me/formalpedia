-- Prove2me | solution 1 for FD1D.V5.Transport.iterate_refreshedLaw_lawInvariant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:12:10.667991+00:00
-- url     : https://prove2.me/submissions/8411951d-40da-458c-9be4-4bf809295f9a

import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
import Definitions.hex_5e.hex_f5.Def_FD1D_V5_Symmetry
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_51.hex_17.Def_FD1D_Spatial
import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
import Theorems.hex_66.hex_29.Thm_FD1D_TreeSymmetry_inventoryPerm_eq_inventoryStatePerm
import Theorems.hex_2f.hex_8d.Thm_FD1D_V5_TreeSymmetry_kernel_equivariant
import Theorems.hex_32.hex_40.Thm_FD1D_assignmentState_perm
import Theorems.hex_e5.hex_0e.Thm_FD1D_iterate_refreshedLaw_lawInvariant_of_compatible


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Transport
noncomputable section
open scoped BigOperators
open Set MeasureTheory
variable {L m : ℕ}
namespace FD1D.V5.Transport
theorem _root_.solution
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (n : ℕ) (d : Fin L) (v : DyadicNode d.val) :
    FiniteKernel.LawInvariant
      ((Dynamics.kernel a ha hm).iterate n (refreshedLaw L m))
      (FD1D.TreeSymmetry.inventorySwap d.isLt v) := by
  apply iterate_refreshedLaw_lawInvariant_of_compatible
    (Dynamics.kernel a ha hm)
    (FD1D.TreeSymmetry.leafSwap d.isLt v)
    (FD1D.TreeSymmetry.inventorySwap d.isLt v)
  · intro omega
    calc
      assignmentState
          (assignmentPerm (FD1D.TreeSymmetry.leafSwap d.isLt v) omega) =
          inventoryStatePerm (FD1D.TreeSymmetry.leafSwap d.isLt v)
            (assignmentState omega) :=
        assignmentState_perm (FD1D.TreeSymmetry.leafSwap d.isLt v) omega
      _ = FD1D.TreeSymmetry.inventorySwap d.isLt v
          (assignmentState omega) := by
        rw [FD1D.TreeSymmetry.inventorySwap,
          FD1D.TreeSymmetry.inventoryPerm_eq_inventoryStatePerm]
  · exact V5.TreeSymmetry.kernel_equivariant d.isLt v a ha hm
end FD1D.V5.Transport
