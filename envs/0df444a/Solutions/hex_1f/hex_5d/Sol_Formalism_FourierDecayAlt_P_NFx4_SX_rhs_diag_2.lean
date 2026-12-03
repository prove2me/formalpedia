-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.SX.rhs_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:12:04.772349+00:00
-- url     : https://prove2.me/submissions/b72b34bc-3c16-430d-b169-b07a96416f79

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_9c.hex_c5.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_diagonal
import Theorems.hex_9a.hex_78.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_normal_form_diagonal
import Theorems.hex_31.hex_72.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_GGx
import Theorems.hex_c5.hex_b6.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_projection_upper_left_block
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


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
theorem _root_.solution (u v : ℂ) (ρ : M.Ty P) :
    Pj d.κ ρ * (d.QQ u 1 1 * d.QQ v 0 0) * Pj d.κ ρ = (M.xC P ρ u * M.wC P ρ v) • Pj d.κ ρ +
      (M.xC P ρ u * M.xC P ρ v) • (d.L.GG * d.L.GG * (d.L.m0 v * d.L.l0 v) * Pj d.κ ρ) := by
  have e1 : Pj d.κ ρ * (d.QQ u 1 1 * d.QQ v 0 0) * Pj d.κ ρ =
      M.xC P ρ u • (d.L.GG * (Pj d.κ ρ * d.QQ v 0 0 * Pj d.κ ρ)) := by
    rw [show Pj d.κ ρ * (d.QQ u 1 1 * d.QQ v 0 0) * Pj d.κ ρ = (Pj d.κ ρ * d.QQ u 1 1) * (d.QQ v 0 0 * Pj d.κ ρ) by
      simp only [mul_assoc]]
    rw [normal_form_diagonal d u, Pj_GGx hd, smul_mul_assoc]
    congr 1
    simp only [mul_assoc]
  rw [e1, projection_upper_left_block hd, mul_add, mul_smul_comm, mul_smul_comm, smul_add, smul_smul, smul_smul]
  congr 1
  · rw [← mul_assoc, d.L.GG_GGi, one_mul]
  · congr 1; simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.NFx4.SX
