-- Prove2me | solution 1 for GlobalTheory.Mem.An.GoodBound.psiChi_bound_of_goodFor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:23:10.595436+00:00
-- url     : https://prove2.me/submissions/d2980ad9-6ec8-4898-af85-8119f2897ee4

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_e4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZerosInWindowFiniteAndPosOrder
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIndicatorLeZsumR
import Definitions.hex_a5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Psi0TruncatedExplicitFormula
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiChiPowerSavingBound
import Theorems.hex_de.hex_58.Thm_GlobalTheory_Mem_An_GoodBound_low_le
import Theorems.hex_a9.hex_80.Thm_GlobalTheory_Mem_An_GoodBound_low_nonneg
import Theorems.hex_eb.hex_b4.Thm_GlobalTheory_Mem_An_GoodBound_norm_zsum_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_32.Thm_GlobalTheory_Mem_An_ExplUsed_explicit_formula_used
import Theorems.hex_ed.hex_fd.Thm_GlobalTheory_Mem_An_zsumR_recip_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.GoodBound
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.An.GoodBound
theorem _root_.solution : GlobalTheory.Mem.An.ExplChi → GlobalTheory.Mem.An.LogDerOne → GlobalTheory.Mem.An.ZeroCount → Formalism.ZeroFreeDirichlet.ZFRDirichlet → GlobalTheory.Mem.An.ExplZeta → ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (Q : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 3 ≤ Q → χ ≠ 1 → GlobalTheoryTheory.GoodFor Q χ → ∀ u : ℝ, 2 ≤ u → ‖psiChi χ u‖ ≤ C₁ * (u ^ (1 - (1 : ℝ) / 400) * Real.log (u * Q) ^ 2 + u / Q * Real.log (u * Q) ^ 2) := by
  intro hE hL hZ _ hE0
  obtain ⟨C, hC⟩ := ExplUsed.explicit_formula_used hE0 hE hL
  obtain ⟨D, hD⟩ := zsumR_recip_le hZ
  refine ⟨|C| * (5 + 800 * |D|) + 801 * |D| + 1, by positivity, ?_⟩
  intro Q q _ χ hQ hχ hg u hu
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hqQ : (q : ℝ) ≤ Q := hg.2.2.1
  obtain ⟨T, hT2, hTu, hTQ, huT⟩ : ∃ T : ℝ, 2 ≤ T ∧ T ≤ u ∧ T ≤ Q ∧ u / T ≤ 1 + u / Q := by
    have : 0 ≤ u / Q := by positivity
    rcases le_total u Q with h | h
    · exact ⟨u, hu, le_rfl, h, by rw [div_self (by linarith)]; linarith⟩
    · exact ⟨Q, by linarith, h, le_rfl, by linarith⟩
  have h1 := hC q χ hg.1 u T hT2 hTu
  obtain ⟨h2, h3⟩ := hD q χ hg.1 T hT2
  have h4 := norm_zsum_le hg hTQ (by linarith : (1 : ℝ) ≤ u)
  have h5 := low_le hg (by linarith : (1 : ℝ) ≤ Q)
  have h6 := low_nonneg χ
  have hpsi : GlobalTheoryTheory.psi0 χ u = psiChi χ u := by
    simp [GlobalTheoryTheory.psi0, psiChi, hχ]
  rw [hpsi] at h1
  set S := zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)
  set A := u ^ (1 - (1 : ℝ) / 400)
  set L := Real.log (u * Q) with hLdef
  set N := zsumR χ 0 1 (fun _ => (1 : ℝ))
  set R := zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)
  set H := zsumR χ 0 T (fun ρ => if 1 < |ρ.im| then 1 / ‖ρ‖ else 0)
  have hA1 : 1 ≤ A := Real.one_le_rpow (by linarith) (by norm_num)
  have hP : 6 ≤ u * Q := by nlinarith
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hLL : L ≤ L ^ 2 := by nlinarith
  have h2L : Real.log ((u * Q) ^ 2) = 2 * L := by rw [Real.log_pow, hLdef]; norm_num
  have l1 : Real.log (q * T) ^ 2 ≤ L ^ 2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by nlinarith))
      (Real.log_le_log (by nlinarith) (by nlinarith)) 2
  have hqu : (q : ℝ) * u ≤ u * Q := by nlinarith
  have hqu1 : (1 : ℝ) ≤ q * u := by nlinarith
  have l2 : Real.log (3 * q) ≤ 2 * L := by
    rw [← h2L]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have l2' : 0 ≤ Real.log (3 * q) := Real.log_nonneg (by linarith)
  have l3 : Real.log (q * u) ≤ L := Real.log_le_log (by linarith) hqu
  have l3' : 0 ≤ Real.log (q * u) := Real.log_nonneg hqu1
  have l4 : Real.log (q * u * T) ^ 2 ≤ (2 * L) ^ 2 := by
    refine pow_le_pow_left₀ (Real.log_nonneg (by nlinarith)) ?_ 2
    rw [← h2L, sq]
    exact Real.log_le_log (by positivity)
      (mul_le_mul hqu (by nlinarith) (by linarith) (by linarith))
  have hB : 0 ≤ u / Q := by positivity
  set B := u / Q
  have hD0 := abs_nonneg D
  have hC0 := abs_nonneg C
  have hM : 0 ≤ L ^ 2 := sq_nonneg _
  have hN : N ≤ 2 * (|D| * L ^ 2) := by
    have := h3.trans ((mul_le_mul_of_nonneg_right (le_abs_self D) l2').trans
      (mul_le_mul_of_nonneg_left (l2.trans (by linarith : 2 * L ≤ 2 * L ^ 2)) hD0))
    linarith
  have hH : H ≤ |D| * L ^ 2 :=
    h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left l1 hD0))
  have hS : ‖S‖ ≤ A * (801 * (|D| * L ^ 2)) :=
    h4.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have e1 : u * Real.log (q * u * T) ^ 2 / T ≤ (1 + B) * (2 * L) ^ 2 := by
    rw [mul_div_right_comm]
    exact mul_le_mul huT l4 (sq_nonneg _) (by linarith)
  have e0 : 0 ≤ u * Real.log (q * u * T) ^ 2 / T := by positivity
  set M := L ^ 2
  have hAM : M ≤ A * M := le_mul_of_one_le_left hM hA1
  have hBM : 0 ≤ B * M := mul_nonneg hB hM
  have hDM : |D| * M ≤ |D| * (A * M + B * M) := mul_le_mul_of_nonneg_left (by linarith) hD0
  have hDM' : |D| * (A * M) ≤ |D| * (A * M + B * M) := mul_le_mul_of_nonneg_left (by linarith) hD0
  have e2 : u * Real.log (q * u * T) ^ 2 / T + Real.log (q * u) + R ≤
      (5 + 800 * |D|) * (A * M + B * M) := by
    have : (1 + B) * (2 * L) ^ 2 = 4 * M + 4 * (B * M) := by simp only [M]; ring
    have h7 : (5 + 800 * |D|) * (A * M + B * M) = 5 * (A * M) + 5 * (B * M) + 800 * (|D| * (A * M + B * M)) := by
      ring
    linarith
  have e3 := h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)).trans
    (mul_le_mul_of_nonneg_left e2 hC0))
  have htri : ‖psiChi χ u‖ ≤ ‖psiChi χ u + S‖ + ‖S‖ := by
    simpa using norm_sub_le (psiChi χ u + S) S
  have h8 : A * (801 * (|D| * M)) = 801 * (|D| * (A * M)) := by ring
  have h9 : (|C| * (5 + 800 * |D|) + 801 * |D| + 1) * (A * M + B * M) =
      |C| * ((5 + 800 * |D|) * (A * M + B * M)) + 801 * (|D| * (A * M + B * M)) + (A * M + B * M) := by ring
  linarith
end GlobalTheory.Mem.An.GoodBound
