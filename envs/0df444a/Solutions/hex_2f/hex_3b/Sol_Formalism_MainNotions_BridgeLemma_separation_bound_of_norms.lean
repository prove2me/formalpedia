-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.separation_bound_of_norms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:27:15.68676+00:00
-- url     : https://prove2.me/submissions/23eb9bfa-7c4d-45dc-be46-75ef3ca4dfc2

import Definitions.hex_9c.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyExponentOfFormalDegree
import Definitions.hex_eb.hex_f6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CriticalLevelLowOfRefined
import Definitions.hex_3a.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaFactorisation
import Definitions.hex_6b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmRingIdempotentUnitRatioIdentity
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Theorems.hex_a4.hex_5a.Thm_Formalism_MainNotions_BridgeLemma_product_local_ratios_le
import Theorems.hex_ff.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_szf_num
import Theorems.hex_56.hex_75.Thm_Formalism_MainNotions_BridgeLemma_szf_sizes
import Theorems.hex_e2.hex_e6.Thm_Formalism_MainNotions_BridgeLemma_szf_BB
import Theorems.hex_3d.hex_70.Thm_Formalism_MainNotions_BridgeLemma_szf_Vbound
import Theorems.hex_17.hex_b7.Thm_Formalism_FourierDecayAlt_P_final_smallness
import Theorems.hex_75.hex_9b.Thm_Formalism_FourierDecayAlt_P_theta_lower_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_7e.hex_e9.Thm_Formalism_MainNotions_BridgeLemma_Tr_pos
import Theorems.hex_58.hex_96.Thm_Formalism_MainNotions_BridgeLemma_five_le_k
import Theorems.hex_43.hex_43.Thm_Formalism_MainNotions_BridgeLemma_log_b
import Theorems.hex_dc.hex_31.Thm_Formalism_MainNotions_BridgeLemma_m_eq
import Theorems.hex_bd.hex_a9.Thm_Formalism_MainNotions_BridgeLemma_m_le_k
import Theorems.hex_69.hex_fa.Thm_Formalism_MainNotions_BridgeLemma_one_le_f
import Theorems.hex_ae.hex_35.Thm_Formalism_MainNotions_BridgeLemma_one_lt_b
import Theorems.hex_05.hex_fb.Thm_Formalism_MainNotions_BridgeLemma_sze_facts
import Theorems.hex_28.hex_6b.Thm_Formalism_MainNotions_BridgeLemma_tfFacts_of
import Theorems.hex_8b.hex_65.Thm_Formalism_MainNotions_BridgeLemma_tf_ka
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.FourierDecayAlt Finset
open scoped nonZeroDivisors NumberField
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (CA c5 C4 C0 cT : ℝ) (hCA : 1 ≤ CA) (hcT : 0 < cT) :
    ∃ K0 Cl0 : ℝ, ∀ (D : D7) (large₂ : SizeData₂ D) (C' Cl Cg cb Cu CT : ℝ), SzfNormDD D → SzfNormG D →
      K0 ≤ D.R.k → Cl0 ≤ Cl → LocalBesselAndTopKernel.MassRatioTheoremTwo D large₂ C0 C' Cl Cg cb Cu cT CT C4 c5 CA := by
  obtain ⟨n4, hn4⟩ : ∃ n4 : ℕ, C4 ≤ n4 := ⟨⌈C4⌉₊, Nat.le_ceil C4⟩
  obtain ⟨n5, hn5, hn51⟩ : ∃ n5 : ℕ, c5 ≤ n5 ∧ 1 ≤ n5 :=
    ⟨⌈c5⌉₊ + 1, by push_cast; linarith [Nat.le_ceil c5], by omega⟩
  have hn5R : (1 : ℝ) ≤ n5 := by exact_mod_cast hn51
  obtain ⟨k0, hk0⟩ := Formalism.FourierDecayAlt.P.final_smallness CA (n5 : ℝ) hCA (by linarith)
  refine ⟨max k0 (4000 * (C0 * Real.exp 9) ^ 2 * CA ^ 2),
    max (max (2 * n4 + 2 * n5 + 4) ((n4 + 2 * n5 + 1) / cT)) 16, ?_⟩
  intro D large₂ C' Cl Cg cb Cu CT hdd hgn hK hCl hh h2a h2e u u' l hl1 hl2 hne x L hx hL
  have hKa : k0 ≤ D.R.k := by exact_mod_cast le_trans (le_max_left _ _) hK
  have hKb := le_trans (le_max_right _ _) hK
  have hCl1 : (2 * n4 + 2 * n5 + 4 : ℝ) ≤ Cl := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hCl
  have hCl2 : (n4 + 2 * n5 + 1 : ℝ) ≤ Cl * cT := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hCl
    rwa [div_le_iff₀ hcT] at this
  have hCl3 : (16 : ℝ) ≤ Cl := le_trans (le_max_right _ _) hCl
  obtain ⟨-, hv, hg25⟩ := sze_facts hh
  have F := tfFacts_of (⟨hh.2.1, hh.1, hh.2.2⟩ : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0)
  have a6 : Cl * large₂.sc.L ≤ (D.R.f : ℝ) * Real.log D.R.k := hh.2.1.2.2.2.2.2.1
  have hC0 := hh.2.2
  obtain ⟨hka, hkapi⟩ := tf_ka D hv
  have hk5 : (5 : ℝ) ≤ D.R.k := by exact_mod_cast five_le_k D
  have hk1 : (1 : ℝ) ≤ D.R.k := by linarith
  have hCt : 1 ≤ C0 * Real.exp 9 := one_le_mul_of_one_le_of_one_le hC0 (Real.one_le_exp (by norm_num))
  have hTT : 0 < Tr D u * Tr D u' := mul_pos (Tr_pos D u) (Tr_pos D u')
  have hDel0 : (0 : ℝ) < D.s.Del := by exact_mod_cast D.s.Del_pos
  have hf1 := one_le_f D
  have hb1 := one_lt_b large₂
  have hmR : (D.R.m : ℝ) = 2 * D.R.rS + 2 := by exact_mod_cast m_eq D
  have hm2 : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have hX4 : (1 : ℝ) ≤ (D.R.k : ℝ) ^ n4 := one_le_pow₀ hk1
  have hX5 : (1 : ℝ) ≤ (D.R.k : ℝ) ^ n5 := one_le_pow₀ hk1
  obtain ⟨hΔ, hsT⟩ := szf_sizes hh.2.1 n4 n5 hcT hCl1 hCl2 u u'
  have hNeq : NA D = 10 * (D.R.m : ℝ) := by unfold NA; rw [hmR]; ring
  have hN0 : 0 < NA D := by rw [hNeq]; linarith
  have hN20 : 20 ≤ NA D := by rw [hNeq]; linarith
  have hN : NA D ≤ 10 * (D.R.k : ℝ) := by rw [hNeq]; linarith [m_le_k D]
  obtain ⟨hI, hN3, hCpi, q1, q2, q3⟩ := szf_num (D.R.k : ℝ) (D.s.Del : ℝ) (Real.sqrt (Tr D u * Tr D u'))
    (C0 * Real.exp 9) CA (NA D) ((D.R.k : ℝ) ^ n4) ((D.R.k : ℝ) ^ n5) hk1 hCA hCt hN0 hN hX4 hX5 hKb hΔ hsT
  have hcast : ((D.R.k ^ (2 * n4) : ℕ) : ℝ) = ((D.R.k : ℝ) ^ n4) ^ 2 := by push_cast; ring
  have hsq : Real.sqrt ((D.R.k ^ (2 * n4) : ℕ) : ℝ) = (D.R.k : ℝ) ^ n4 := by
    rw [hcast, Real.sqrt_sq (by linarith)]
  have hba : ∀ v, (x v).b - (x v).a = (D.s.Del : ℝ) / 2 - 5 / 2 := by
    intro v
    rw [(hx.2 v).1, (hx.2 v).2.1]; ring
  have hN3' : 5 / 2 ≤ NA D ^ 3 := by
    have : NA D ≤ NA D ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  obtain ⟨hB, hB1⟩ := szf_BB hh h2e u u' l hl1 hl2 hne x hx n4 hn4 (by linarith) hN3' hN3
  obtain ⟨hV0, hor⟩ := szf_Vbound D hdd hgn u u' CA (C0 * Real.exp 9) ((D.s.Del : ℝ) / 2 - 5 / 2) (D.R.k ^ (2 * n4))
    x L hL hI hba hCA (by linarith) hka hkapi (by linarith) hN0 hCpi (product_local_ratios_le F h2a u u') hB hB1
  have hThdef : ThA D CA u u' x L =
      ThInvF D CA CA (NA D) (Tr D u) (Tr D u') (gE D) x L ^ (-(1 / (D.R.f : ℝ))) := rfl
  rw [hThdef]
  generalize ThInvF D CA CA (NA D) (Tr D u) (Tr D u') (gE D) x L = V at hV0 hor ⊢
  have hTh0 : 0 < V ^ (-(1 / (D.R.f : ℝ))) := Real.rpow_pos_of_pos hV0 _
  have hThf : ((V ^ (-(1 / (D.R.f : ℝ)))) ^ D.R.f)⁻¹ = V := by
    have hf0 : (D.R.f : ℝ) ≠ 0 := by linarith
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le,
      show -(1 / (D.R.f : ℝ)) * (D.R.f : ℝ) = -1 by field_simp, Real.rpow_neg_one, inv_inv]
  generalize V ^ (-(1 / (D.R.f : ℝ))) = Th at hTh0 hThf ⊢
  rw [← hThf] at hor
  have hf1' : 1 ≤ D.R.f := by exact_mod_cast hf1
  have TL := Formalism.FourierDecayAlt.P.theta_lower_bound D.R.f (D.R.k ^ (2 * n4)) CA 1 (C0 * Real.exp 9) (NA D)
    ((D.s.Del : ℝ) / 2 - 5 / 2) (D.s.Del : ℝ)
    (Tr D u * Tr D u') Th hf1' (Nat.one_le_pow _ _ (by have := five_le_k D; omega)) hCA one_pos hCt hN0 hI hDel0 hTT
    hTh0 hCpi hor
  rw [hsq, hcast] at TL
  have hkTh : (D.R.k : ℝ) ^ n5 ≤ Th := le_trans (le_min (le_min q1 q2) q3) TL
  refine ⟨le_trans ?_ hkTh, ?_⟩
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hk1 hn5
  · have hmf : 2 * D.R.rS + 2 ≤ D.R.f := by
      rw [← m_eq D]
      have := D.R.m_le_f
      simpa [Ranks.f, Ranks.n] using this
    have h16 : (16 : ℝ) ≤ (n5 : ℝ) * Cl := by
      have : (1 : ℝ) * Cl ≤ (n5 : ℝ) * Cl := mul_le_mul_of_nonneg_right hn5R (by linarith)
      linarith
    have FS := (hk0 D.R.k D.R.rS D.R.f large₂.sc.b Cl Th hKa hmf hb1.le h16
      (by rw [log_b]; exact a6) (by rw [Real.rpow_natCast]; exact hkTh)).2
    rw [Real.rpow_natCast, Real.rpow_neg (by linarith), show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine le_trans ?_ FS
    have hp : 0 ≤ ((D.R.rS : ℝ) + 1) * (CA / Th) ^ D.R.f := by positivity
    calc ((D.R.rS : ℝ) + 1) * (CA / Th) ^ D.R.f = 1 * (((D.R.rS : ℝ) + 1) * (CA / Th) ^ D.R.f) := by ring
      _ ≤ CA * (((D.R.rS : ℝ) + 1) * (CA / Th) ^ D.R.f) := mul_le_mul_of_nonneg_right hCA hp
      _ = _ := by ring
end Formalism.MainNotions.BridgeLemma
