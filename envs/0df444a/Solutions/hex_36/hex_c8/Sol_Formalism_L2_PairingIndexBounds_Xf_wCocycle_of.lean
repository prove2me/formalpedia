-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.wCocycle_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:00:31.500274+00:00
-- url     : https://prove2.me/submissions/3988e8af-4407-449e-8c4f-3db2ba8e69fd

import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
import Definitions.hex_8a.hex_3c.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_NegOneZpowEqOfParity
import Theorems.hex_70.hex_f2.Thm_Formalism_L2_PairingIndexBounds_Xf_hfInt_of
import Theorems.hex_e3.hex_ef.Thm_Formalism_L2_PairingIndexBounds_Xf_Hf_nsmul_left
import Theorems.hex_73.hex_0d.Thm_Formalism_L2_PairingIndexBounds_Xf_Hf_nsmul_right
import Theorems.hex_aa.hex_a9.Thm_Formalism_L2_PairingIndexBounds_Xf_qH_int
import Theorems.hex_e1.hex_66.Thm_Formalism_L2_PairingIndexBounds_Xf_pow_add_smul_mem_lattice
import Theorems.hex_b4.hex_a8.Thm_Formalism_L2_PairingIndexBounds_Xf_wPh_pow_eq
import Theorems.hex_8f.hex_09.Thm_Formalism_L2_PairingIndexBounds_Xf_cf_sq
import Theorems.hex_c6.hex_c4.Thm_Formalism_L2_PairingIndexBounds_Xf_cf_pow
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f0.hex_64.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_add_left
import Theorems.hex_27.hex_9c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_add_right
import Theorems.hex_9c.hex_b2.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_Hf_re_swap
import Theorems.hex_cd.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_U
import Theorems.hex_e6.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_smul
import Theorems.hex_ac.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_sqrt_d_pos
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {D : D7} {N N' : ℕ}
namespace Formalism.L2.PairingIndexBounds.Xf
theorem _root_.solution (hA : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.HfIntRec) (D : D7) : wCocycle D := by
  intro p hpF cc δ hcc hδ hp2 N N' L L' hL x y ⟨kx, hx⟩ ⟨ky, hy⟩
  have hp := hpF.out
  have hI := hfInt_of hA hcc hδ hL
  have hX : (p ^ (kx + ky) : ℕ) • x ∈ La D (tor0 D cc δ) L L' := pow_add_smul_mem_lattice hx
  have hY : (p ^ (kx + ky) : ℕ) • y ∈ La D (tor0 D cc δ) L L' := by
    have := pow_add_smul_mem_lattice (j := kx) hy
    rwa [Nat.add_comm ky kx] at this
  have hS : (p ^ (kx + ky) : ℕ) • (x + y) ∈ La D (tor0 D cc δ) L L' := by
    rw [nsmul_add]; exact add_mem hX hY
  obtain ⟨mX, hqX, -⟩ := qH_int _ hI hX
  obtain ⟨mY, hqY, -⟩ := qH_int _ hI hY
  obtain ⟨mS, hqS, -⟩ := qH_int _ hI hS
  obtain ⟨a, b, hab, hH⟩ := hI _ hX _ hY
  have hwx := wPh_pow_eq _ hp hp2 hqX
  have hwy := wPh_pow_eq _ hp hp2 hqY
  have hws := wPh_pow_eq _ hp hp2 hqS
  set P : ℕ := p ^ (kx + ky) with hPdef
  set T := tor0 D cc δ with hT
  have hs := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.sqrt_d_pos D

  have e1 : (Hf D T (P • x + P • y) (P • x + P • y)).re =
      (Hf D T (P • x) (P • x)).re + (Hf D T (P • y) (P • y)).re + 2 * (Hf D T (P • x) (P • y)).re := by
    rw [Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_add_left, Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_add_right,
      Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_add_right, Complex.add_re, Complex.add_re, Complex.add_re,
      Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.Hf_re_swap T (P • x) (P • y)]
    ring
  have ere : (Hf D T (P • x) (P • y)).re = a / Real.sqrt D.host.d := by rw [hH]; simp
  have hrel : (mS : ℝ) = mX + mY + a := by
    rw [← hqS, ← hqX, ← hqY, nsmul_add]
    simp only [qH]
    rw [e1, ere]
    field_simp
  have hrelZ : mS = mX + mY + a := by exact_mod_cast hrel

  have him : ((P ^ 2 : ℕ) : ℝ) * (Hf D T x y).im = b := by
    have h0 := congrArg Complex.im hH
    rw [Hf_nsmul_left, Hf_nsmul_right] at h0
    have h1 : ((P : ℂ) * ((P : ℂ) * Hf D T x y)).im = (P : ℝ) * ((P : ℝ) * (Hf D T x y).im) := by
      rw [show (P : ℂ) = ((P : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    rw [h1] at h0
    have h2 : ((((a : ℝ) / Real.sqrt D.host.d : ℝ) : ℂ) + (b : ℂ) * Complex.I).im = b := by simp
    rw [h2] at h0
    rw [← h0]; push_cast; ring
  set cf0 := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.cf T x y with hcf0
  have hS2 : wPh D T p (x + y) * wPh D T p (x + y) = 1 := by
    rw [hws, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul]
    exact (even_two_mul mS).neg_one_zpow
  have hc : wPh D T p x * wPh D T p y * wPh D T p (x + y) * cf0 =
      (-1 : ℂ) ^ (mX + mY + mS) * cf0 := by
    rw [hwx, hwy, hws, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have hQodd : Odd ((P ^ 2 : ℕ) : ℤ) := by
    have : Odd (p : ℤ) := by
      rcases hp.eq_two_or_odd' with h2 | ho
      · exact absurd h2 hp2
      · exact_mod_cast ho
    push_cast
    exact (this.pow).pow
  refine ⟨wPh D T p x * wPh D T p y * wPh D T p (x + y) * cf0, 2 * (kx + ky), ?_, ?_, ?_⟩
  · rw [hc, mul_pow, show p ^ (2 * (kx + ky)) = P ^ 2 by rw [hPdef]; ring,
      hcf0, cf_pow T x y (P ^ 2) b him, ← zpow_natCast, ← zpow_mul,
      ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    apply Even.neg_one_zpow
    obtain ⟨t, ht⟩ := hQodd
    obtain ⟨e, he⟩ := hab
    rw [ht, hrelZ]
    exact ⟨(mX + mY) * (2 * t + 1) + a * t + e, by linear_combination he⟩
  · rw [hc, mul_pow, hcf0, cf_sq, ← zpow_natCast, ← zpow_mul]
    rw [(show Even ((mX + mY + mS) * ((2 : ℕ) : ℤ)) from ⟨mX + mY + mS, by push_cast; ring⟩).neg_one_zpow,
      one_mul]
  · intro G
    funext z
    simp only [Wop]
    rw [show Wop D T p y G = fun w => wPh D T p y * U D T y G w from rfl, Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.U_smul, Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.U_U]
    linear_combination (-(wPh D T p x * wPh D T p y * cf0 * U D T (x + y) G z)) * hS2
end Formalism.L2.PairingIndexBounds.Xf
