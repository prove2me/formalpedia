-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.projection_lower_sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:51:55.287153+00:00
-- url     : https://prove2.me/submissions/84bf17ee-f930-45fb-a179-fbb3847ea0bd

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_5b.hex_57.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_of_up
import Theorems.hex_32.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kap_Pj
import Theorems.hex_45.hex_b5.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_P_SS_P
import Theorems.hex_13.hex_e2.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_ee_not_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (Y : ℂ) (ρ : M.Ty P) : Pj d.κ ρ * d.weightedSumBis Y * Pj d.κ ρ = 0 := by
  unfold Q.NFData.weightedSumBis
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← mul_assoc, mul_assoc, kap_Pj, mul_smul_comm, P_SS_P hd, if_neg (fun h => ee_not_self hi ρ (off_of_up h)),
    smul_zero]
end Formalism.FourierDecayAlt.P.NFx4.SX
