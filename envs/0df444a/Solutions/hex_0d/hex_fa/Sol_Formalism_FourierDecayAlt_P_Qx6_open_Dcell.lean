-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.open_Dcell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T18:21:04.775563+00:00
-- url     : https://prove2.me/submissions/d23639f8-7b00-4f53-a5dc-86563bac86d1

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Theorems.hex_bc.hex_5b.Thm_Formalism_FourierDecayAlt_P_Qx6_open_step
import Theorems.hex_97.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx6_Dcell_succ
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_Qx6_open_const
import Theorems.hex_f0.hex_ff.Thm_Formalism_FourierDecayAlt_P_Qx6_Dcell_zero
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution {D : Set (Mx k r)} (hD : IsOpen D) (i : Fin (r + 1)) : IsOpen (UU (Dcell D i)) := by
  induction i using Fin.induction with
  | zero =>
    rw [Dcell_zero]
    exact open_const hD
  | succ l ih =>
    rw [Dcell_succ]
    exact open_step l ih
end Formalism.FourierDecayAlt.P.Qx6
