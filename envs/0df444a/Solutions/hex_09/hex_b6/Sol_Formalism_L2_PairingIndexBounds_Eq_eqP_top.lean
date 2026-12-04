-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.eqP_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:31:04.14791+00:00
-- url     : https://prove2.me/submissions/8caf0bee-848e-4810-9319-b996c75d1652

import Definitions.hex_a2.hex_d1.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_EqPOfSplit
import Definitions.hex_04.hex_b3.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_RightMoveTrianglesHold
import Definitions.hex_29.hex_19.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_SecondConstantHolds
import Definitions.hex_43.hex_44.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PolFamInhabited
import Theorems.hex_72.hex_f2.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_left_move_triangles_hold
import Theorems.hex_ea.hex_8e.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_right_move_triangles_hold
import Theorems.hex_9c.hex_b4.Thm_Formalism_L2_PairingIndexBounds_Eq_Sq_eqP_of_split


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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution (B : Ker.Base D cc δ) (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hδ0 : δ ≠ 0)
    (hS : B.StdOK) (χ : TaylorLogMetric.IdE D → ℂ) (hχ : TaylorLogMetric.IsChi D χ) (hSp : Sq.SqSplit B) : B.EqP χ :=
  Sq.eqP_of_split B hcc hδ hδ0 hS χ hχ hSp (Mu.left_move_triangles_hold hcc hδ hδ0 B hS) (Mu.right_move_triangles_hold hcc hδ hδ0 B hS)
end Formalism.L2.PairingIndexBounds.Eq
