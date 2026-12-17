-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.PairingIndexBounds.Eq.eqP_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:59:34.770623+00:00
-- url     : https://prove2.me/submissions/90faf71b-12ea-4fe9-8c3a-87b44bf07667

import Definitions.hex_53.hex_c2.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SqFinal
import Definitions.hex_f0.hex_f4.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_MuFinal
import Definitions.hex_ee.hex_dd.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_SecondConstantHolds
import Definitions.hex_2a.hex_e0.Def_Formalism_LocalToGlobal_KernelLattices_ColumnData_ColumnDataEquations_PolFamInhabited
import Theorems.hex_9d.hex_c8.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_left_move_triangles_hold
import Theorems.hex_d7.hex_fd.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Mu_right_move_triangles_hold
import Theorems.hex_be.hex_1d.Thm_Formalism_L2_Ker_Cd_PairingIndexBounds_Eq_Sq_eqP_of_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.Cd Formalism.L2.Ker.Cd.PairingIndexBounds Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
open Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds
open Formalism.MainNotions
variable {D : Car} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
theorem _root_.solution (B : Cd.Base D cc δ) (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hδ0 : δ ≠ 0)
    (hS : B.StdOK) (χ : TaylorLogMetric.IdE D → ℂ) (hχ : TaylorLogMetric.IsChi D χ) (hSp : Sq.SqSplit B) : B.EqP χ :=
  Sq.eqP_of_split B hcc hδ hδ0 hS χ hχ hSp (Mu.left_move_triangles_hold hcc hδ hδ0 B hS) (Mu.right_move_triangles_hold hcc hδ hδ0 B hS)
end Formalism.L2.Ker.Cd.PairingIndexBounds.Eq
