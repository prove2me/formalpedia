-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_NFx4_SX_blk_21_12__39076bcdce81
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:20:43.811096+00:00
-- url     : https://prove2.me/submissions/1875dc67-8cb7-4566-b8fa-09007203412b

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_9c.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_lower_left
import Theorems.hex_31.hex_98.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_upper_right
import Theorems.hex_32.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kap_Pj
import Theorems.hex_2b.hex_0b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_normal_form_upper_right
import Theorems.hex_54.hex_3b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_normal_form_lower_left
import Theorems.hex_8f.hex_13.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_blk_21_12
import Theorems.hex_28.hex_c9.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_comm_Pj
import Theorems.hex_f3.hex_b3.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_lower_diagonal
import Theorems.hex_15.hex_4b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_upper_diagonal
import Theorems.hex_43.hex_25.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_projection_lower_sum_zero
import Theorems.hex_c6.hex_83.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_kkZ
import Theorems.hex_26.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_projection_upper_sum_zero
import Theorems.hex_6d.hex_5d.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_gamma_pair
import Theorems.hex_4b.hex_c3.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_lower_upper_diagonal_product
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
theorem _root_.solution (hND : ∀ m ∈ Icc 1 (P.k - 1), d.SS m * star (d.SS m) = d.κ fun ρ => ((M.NrmDown P m ρ : ℝ) : ℂ))
    (u v : ℂ) (ρ : M.Ty P) :
    Pj d.κ ρ * (d.QQ v 1 0 * d.QQ u 0 1) * Pj d.κ ρ =
      (M.xC P ρ v * M.xC P ρ u) • (d.L.GG * d.L.l0 v * d.L.GG * d.L.m0 u * Pj d.κ ρ) +
      (∑ m ∈ Icc 1 (P.k - 1), cdn ρ m v u * ((M.NrmDown P m ρ : ℝ) : ℂ)) • Pj d.κ ρ := by
  rw [normal_form_upper_right, normal_form_lower_left]
  simp only [add_mul, mul_add]
  have z1 : Pj d.κ ρ * (d.L.GG * d.x v * d.L.l0 v * d.S12 u) * Pj d.κ ρ = 0 := by
    rw [show Pj d.κ ρ * (d.L.GG * d.x v * d.L.l0 v * d.S12 u) * Pj d.κ ρ =
      (Pj d.κ ρ * (d.L.GG * d.x v * d.L.l0 v)) * d.S12 u * Pj d.κ ρ by simp only [mul_assoc],
      comm_Pj hd (kappa_commute_lower_diagonal hd · v), mul_assoc, mul_assoc, ← mul_assoc (Pj d.κ ρ), projection_upper_sum_zero hd, mul_zero]
  have z2 : Pj d.κ ρ * (d.weightedSumBis v * (d.L.GG * d.x u * d.L.m0 u)) * Pj d.κ ρ = 0 := by
    rw [show Pj d.κ ρ * (d.weightedSumBis v * (d.L.GG * d.x u * d.L.m0 u)) * Pj d.κ ρ =
      Pj d.κ ρ * d.weightedSumBis v * ((d.L.GG * d.x u * d.L.m0 u) * Pj d.κ ρ) by simp only [mul_assoc],
      ← comm_Pj hd (kappa_commute_upper_diagonal hd · u), ← mul_assoc, projection_lower_sum_zero hd, zero_mul]
  rw [z1, z2, add_zero, zero_add, lower_upper_diagonal_product hd, Q.NFData.x, Q.NFData.x, Pj_kkZ hd (kappa_commute_gamma_pair hd · u v), blk_21_12 hd,
    Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hND m hm, kap_Pj, smul_smul]
  rfl
end Formalism.FourierDecayAlt.P.NFx4.SX
