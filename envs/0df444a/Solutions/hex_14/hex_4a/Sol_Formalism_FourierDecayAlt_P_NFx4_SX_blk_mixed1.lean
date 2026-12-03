-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.blk_mixed1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:06:55.416697+00:00
-- url     : https://prove2.me/submissions/667a4605-3c15-41cf-9cb9-503f30d49e34

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_9c.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_lower_left
import Theorems.hex_31.hex_98.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_upper_right
import Theorems.hex_a5.hex_91.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_mul
import Theorems.hex_cb.hex_7e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SS
import Theorems.hex_17.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SSs
import Theorems.hex_d7.hex_be.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_kcomm
import Theorems.hex_2b.hex_0b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_normal_form_upper_right
import Theorems.hex_54.hex_3b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_normal_form_lower_left
import Theorems.hex_f3.hex_b3.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_lower_diagonal
import Theorems.hex_15.hex_4b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_upper_diagonal
import Theorems.hex_c1.hex_09.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SSk
import Theorems.hex_dd.hex_a4.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_kSSs
import Theorems.hex_e8.hex_6e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_term_up
import Theorems.hex_5e.hex_37.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_mixed_not_off_l
import Theorems.hex_b0.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_mixed_not_off_j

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
variable {l j : ℕ} (hl : l ∈ Icc 1 (P.k - 1)) (hj : j ∈ Icc 1 (P.k - 1)) (hjl : j ≠ l)
  {ρ σ : M.Ty P} (hσ : Off (ee j + -ee l) ρ σ)
include hl hj hjl hσ
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (u v : ℂ) :
    Pj d.κ σ * (d.QQ u 0 1 * d.QQ v 1 0) * Pj d.κ ρ =
      (M.xEx P {l} σ u * M.xEx P {j} ρ v) • (Pj d.κ σ * (star (d.SS l) * d.SS j) * Pj d.κ ρ) := by
  rw [normal_form_upper_right, normal_form_lower_left]
  simp only [add_mul, mul_add]
  have z1 : Pj d.κ σ * (d.L.GG * d.x u * d.L.m0 u * (d.L.GG * d.x v * d.L.l0 v)) * Pj d.κ ρ = 0 :=
    supp_kcomm hd (fun f => (kappa_commute_upper_diagonal hd f u).mul_right (kappa_commute_lower_diagonal hd f v)) ρ σ
      (mixed_not_off_j hd hl hj hjl hσ (by simp))
  have z2 : Pj d.κ σ * (d.L.GG * d.x u * d.L.m0 u * d.weightedSumBis v) * Pj d.κ ρ = 0 := by
    unfold Q.NFData.weightedSumBis; rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    exact supp_mul d.κ (supp_kcomm hd (kappa_commute_upper_diagonal hd · u)) (supp_SSk hd i _) ρ σ
      (mixed_not_off_l hd hl hj hjl hσ (by simp only [Pi.add_apply, Pi.zero_apply, ee]; split_ifs <;> omega))
  have z3 : Pj d.κ σ * (d.S12 u * (d.L.GG * d.x v * d.L.l0 v)) * Pj d.κ ρ = 0 := by
    unfold Q.NFData.S12; rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun m _ => ?_
    exact supp_mul d.κ (supp_kSSs hd m _) (supp_kcomm hd (kappa_commute_lower_diagonal hd · v)) ρ σ
      (mixed_not_off_j hd hl hj hjl hσ (by simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, ee]; split_ifs <;> omega))
  rw [z1, z2, z3, zero_add, zero_add, zero_add]
  unfold Q.NFData.S12 Q.NFData.weightedSumBis
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single l]
  · rw [term_up hd]
  · intro m _ hml
    rw [term_up hd, supp_mul d.κ (supp_SSs hd m) (supp_SS hd j) ρ σ, smul_zero]
    exact mixed_not_off_l hd hl hj hjl hσ (by simp only [Pi.add_apply, Pi.neg_apply, ee, if_neg hjl, if_neg (Ne.symm hml)]; omega)
  · intro h'; exact absurd hl h'
  · intro i _ hij
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [term_up hd, supp_mul d.κ (supp_SSs hd m) (supp_SS hd i) ρ σ, smul_zero]
    exact mixed_not_off_j hd hl hj hjl hσ (by simp only [Pi.add_apply, Pi.neg_apply, ee, if_neg (Ne.symm hij)]; split_ifs <;> omega)
  · intro h'; exact absurd hj h'
end Formalism.FourierDecayAlt.P.NFx4.SX
