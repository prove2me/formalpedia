-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pe_windows_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:18:39.925664+00:00
-- url     : https://prove2.me/submissions/7d0c59ad-b07a-4a5d-8068-612dbcd9037b

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_85.hex_b6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_scale_pos_alt
import Theorems.hex_6a.hex_21.Thm_Formalism_L2_GlobalTheoryTheory_Loss_rpow_neg_two_eq_inv_sq_alt
import Theorems.hex_44.hex_1d.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_n
import Theorems.hex_e8.hex_5b.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_n_ge
import Theorems.hex_82.hex_bb.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_n_le__82bb07
import Theorems.hex_3e.hex_3a.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_k_ge
import Theorems.hex_d6.hex_8c.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_k_le
import Theorems.hex_8c.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_t_le
import Theorems.hex_3f.hex_1a.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_N_le
import Theorems.hex_ac.hex_f2.Thm_Formalism_L2_GlobalTheoryTheory_Loss_ceil_threshold_prime_le_pow
import Theorems.hex_4c.hex_df.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pow_four_lt_ceil_threshold_prime
import Theorems.hex_2b.hex_1f.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_La
import Theorems.hex_32.hex_f6.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_Sc_le
import Theorems.hex_4d.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_eta_le
import Theorems.hex_2c.hex_3a.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_rho_nonneg
import Theorems.hex_a2.hex_a9.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_th
import Theorems.hex_6b.hex_d2.Thm_Formalism_L2_GlobalTheoryTheory_Loss_scale_sq_le_rank_pow
import Theorems.hex_63.hex_fd.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_d
import Theorems.hex_03.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pe_Y
import Theorems.hex_95.hex_2f.Thm_Formalism_L2_GlobalTheoryTheory_Loss_rank_count_scaled_bounds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ca.hex_cd.Thm_P2M_Formalism_MainNotions_Lnk_rpow_mono__bf202abde2c4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (K : G.Consts) (hK : K.Nonneg) (Cr C bo Cb Cord e : ℝ) (hS : SizesAt L) (h3 : 3 ≤ L.sc.x)
    (hCr1 : 1 ≤ Cr) (hCr : Cr ≤ L.sc.x) (hρ : G.rhoB D K L.sc ≤ L.sc.x ^ (-2 : ℝ))
    (hrG : (Formalism.MainNotions.rG L.sc.eps : ℝ) ≤ L.sc.x)
    (hE7 : L.sc.x ^ (7 : ℝ) ≤ Real.exp (1 / 2 * L.sc.x ^ (L.sc.eps / 4)))
    (hE2 : L.sc.x ^ (2 : ℝ) ≤ Real.exp (1 * L.sc.x ^ (L.sc.ez / 5 - L.sc.ez / 100)))
    (hbo0 : 0 ≤ bo) (hbo : bo ≤ Real.exp (L.sc.x ^ L.sc.eps / 2)) (hCord : 0 ≤ Cord)
    (he : 40 ≤ e) (hc : L.Ct + 3 ≤ e) :
    Windows (pe_parAt L K Cr C bo Cb Cord) e (1 + |C| + |Cb| + Cord) := by
  obtain ⟨sN, sM, sK, sKR, sT, sCond, sQD, sTT, sLa, sRho, sBot, sDe2, sLw, sEta, sNodes, sLstar, sDel, sW, sBm,
    sXpp, sG, sPde, sWords⟩ := hS
  have hx := scale_pos_alt L.sc
  have hinv : 0 ≤ (L.sc.x ^ 2)⁻¹ := by positivity
  have hC1 : max C 0 ≤ 1 + |C| + |Cb| + Cord := by
    have := abs_nonneg Cb
    exact max_le (by linarith [le_abs_self C]) (by linarith [abs_nonneg C])
  have hC2 : max Cb 0 ≤ 1 + |C| + |Cb| + Cord := by
    have := abs_nonneg C
    exact max_le (by linarith [le_abs_self Cb]) (by linarith [abs_nonneg Cb])
  have hrG' : (Formalism.MainNotions.rG L.sc.eps : ℝ) ≤ L.sc.x ^ e := by
    have : L.sc.x ^ (1 : ℝ) ≤ L.sc.x ^ e := Lnk.rpow_mono' _ (by linarith)
    rw [Real.rpow_one] at this
    linarith
  have hβ : max Cb 0 * L.sc.x ^ (-2 : ℝ) ≤ (1 + |C| + |Cb| + Cord) * (L.sc.x ^ 2)⁻¹ := by
    rw [rpow_neg_two_eq_inv_sq_alt]
    exact mul_le_mul_of_nonneg_right hC2 hinv
  have hε1 : L.sc.eps ≤ 1 := by linarith [L.sc.eps_lt]
  have hρ' : G.rhoB D K L.sc ≤ (L.sc.x ^ 2)⁻¹ := by rw [← rpow_neg_two_eq_inv_sq_alt]; exact hρ
  have hCo : Cord ≤ 1 + |C| + |Cb| + Cord := by linarith [abs_nonneg C, abs_nonneg Cb]
  exact ⟨L.sc.eps_pos, hε1, by linarith, by linarith [abs_nonneg C, abs_nonneg Cb],
    ⟨pe_n_ge sN, (pe_n D.R).1⟩, pe_n_le sN he, pe_k_ge sK, pe_k_le sK he, Nat.cast_nonneg _, pe_N_le sM sK h3 he hc,
    Nat.cast_nonneg _, pe_t_le hc, pow_four_lt_ceil_threshold_prime sK h3, ceil_threshold_prime_le_pow sK h3 he, (pe_La sLa).1, (pe_La sLa).2,
    Nat.cast_nonneg _, hrG', L.Sc_pos.le, pe_Sc_le sK sDel h3 hE7, L.etaSz_pos.le, pe_eta_le sEta,
    pe_rho_nonneg K hK, hρ', pe_th.1, pe_th.2, scale_sq_le_rank_pow sK, pe_d sQD hE2,
    le_max_right _ _, hC1, mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hx.le _), hβ, hCord,
    hCo, (pe_Y K hK Cr hCr1 hCr hρ).1, (pe_Y K hK Cr hCr1 hCr hρ).2,
    (rank_count_scaled_bounds sN sM sTT h3).1, (rank_count_scaled_bounds sN sM sTT h3).2, hbo0, hbo⟩
end Formalism.L2.GlobalTheoryTheory.Loss
