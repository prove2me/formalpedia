-- Prove2me | solution 2 for GlobalTheory.UnipLevi.commutator_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:39:27.419374+00:00
-- url     : https://prove2.me/submissions/396749cf-32f1-4b70-b45e-f9857f9e358d

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
import Theorems.hex_a7.hex_f7.Thm_GlobalTheory_UnipLevi_ct_ct
import Theorems.hex_c2.hex_21.Thm_GlobalTheory_UnipLevi_adjG_mul
import Theorems.hex_4b.hex_24.Thm_GlobalTheory_UnipLevi_adjG_add
import Theorems.hex_89.hex_8b.Thm_GlobalTheory_UnipLevi_adjG_sub
import Theorems.hex_13.hex_2f.Thm_GlobalTheory_UnipLevi_adjG_smul
import Theorems.hex_ce.hex_47.Thm_GlobalTheory_UnipLevi_adjG_zero
import Theorems.hex_77.hex_5e.Thm_GlobalTheory_UnipLevi_adjG_one
import Theorems.hex_51.hex_c9.Thm_GlobalTheory_UnipLevi_mul_eq_zero_of_proj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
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
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]
namespace GlobalTheory.UnipLevi
theorem _root_.solution {n r k : ℕ} (s : R →+* R) (hs : ∀ x, s (s x) = x) (t h : R) (ht : (3:R) * t = 1) (hst : s t = t)
    (hh : (2:R) * h = 1)
    (c c' : Matrix (Fin n) (Fin r) R) (b : Matrix (Fin n) (Fin k) R) (K : Matrix (Fin k) (Fin n) R)
    (G Gi : Matrix (Fin n) (Fin n) R) (hG1 : G * Gi = 1) (hG2 : Gi * G = 1) (hGh : cT s G = G)
    (hcc : cT s c * G * c = 0) (hcc' : cT s c * G * c' = 1) (hc'c' : cT s c' * G * c' = 0)
    (hres : 1 - c * (cT s c' * G) - c' * (cT s c * G) = b * K)
    (A : Matrix (Fin n) (Fin n) R) (hAc : A * c = (2:R) • c) (hAb : A * b = b) (hAc' : (2:R) • (A * c') = c')
    (ν : Matrix (Fin n) (Fin n) R) (y : Matrix (Fin r) (Fin k) R) (hνc : ν * c = 0) (hcν : cT s c * G * ν = 0)
    (hνb : ν * b = c * y) (hun : cT s (1 + ν) * G * (1 + ν) = G) :
    ∃ (M Mi Ai : Matrix (Fin n) (Fin n) R) (Z : Matrix (Fin r) (Fin n) R),
      M * Mi = 1 ∧ Mi * M = 1 ∧ A * Ai = 1 ∧ cT s M * G * M = G ∧ (M - 1) * c = 0 ∧
      cT s c * G * (M - 1) = 0 ∧
      (∀ x : Fin n → R, (cT s c * G) *ᵥ x = 0 → (M - 1) *ᵥ x = c *ᵥ (Z *ᵥ x)) ∧ A * M * Ai * Mi = 1 + ν := by
  classical
  have hc'c : cT s c' * G * c = 1 := by
    have : cT s (cT s c * G * c') = cT s c' * G * c := by
      rw [_root_.Formalism.UG.cT_mul, _root_.Formalism.UG.cT_mul, hGh, ct_ct s hs, Matrix.mul_assoc]
    rw [← this, hcc', _root_.Formalism.UG.cT_one]
  obtain ⟨p, hp⟩ : ∃ p : Matrix (Fin n) (Fin n) R, p = c * (cT s c' * G) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : Matrix (Fin n) (Fin n) R, u = c' * (cT s c * G) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Matrix (Fin n) (Fin n) R, q = 1 - p - u := ⟨_, rfl⟩
  have hqb : q = b * K := by rw [hq, hp, hu, hres]
  have hsum : p + q + u = 1 := by rw [hq]; abel
  have mulp : ∀ W : Matrix (Fin n) (Fin n) R, W * p = W * c * (cT s c' * G) := fun W => by
    rw [hp, Matrix.mul_assoc]
  have mulu : ∀ W : Matrix (Fin n) (Fin n) R, W * u = W * c' * (cT s c * G) := fun W => by
    rw [hu, Matrix.mul_assoc]
  have pc : p * c = c := by rw [hp, Matrix.mul_assoc, hc'c, Matrix.mul_one]
  have uc : u * c = 0 := by rw [hu, Matrix.mul_assoc, hcc, Matrix.mul_zero]
  have pc' : p * c' = 0 := by rw [hp, Matrix.mul_assoc, hc'c', Matrix.mul_zero]
  have uc' : u * c' = c' := by rw [hu, Matrix.mul_assoc, hcc', Matrix.mul_one]
  have pp : p * p = p := by rw [mulp, pc, hp]
  have up : u * p = 0 := by rw [mulp, uc, Matrix.zero_mul]
  have pu : p * u = 0 := by rw [mulu, pc', Matrix.zero_mul]
  have uu : u * u = u := by rw [mulu, uc', hu]
  have qp : q * p = 0 := by rw [hq, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, pp, up, sub_self, sub_zero]
  have qu : q * u = 0 := by rw [hq, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, pu, uu, sub_zero, sub_self]
  have pq : p * q = 0 := by rw [hq, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, pp, pu, sub_self, sub_zero]
  have uq : u * q = 0 := by rw [hq, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, up, uu, sub_zero, sub_self]
  have qq : q * q = q := by
    calc q * q = q * (1 - p - u) := by rw [← hq]
      _ = q := by rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, qp, qu, sub_zero, sub_zero]
  have qc : q * c = 0 := by rw [hq, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, pc, uc, sub_self, sub_zero]
  have cGp : cT s c * G * p = 0 := by rw [hp, ← Matrix.mul_assoc, hcc, Matrix.zero_mul]
  have cGq : cT s c * G * q = 0 := by
    rw [hq, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, cGp, hu, ← Matrix.mul_assoc, hcc', Matrix.one_mul, sub_zero,
      sub_self]

  have Ap : A * p = (2:R) • p := by rw [hp, ← Matrix.mul_assoc, hAc, Matrix.smul_mul]
  have Ac' : A * c' = h • c' := by
    have := congrArg (fun W => h • W) hAc'
    simp only [smul_smul] at this
    rwa [mul_comm h 2, hh, one_smul] at this
  have Au : A * u = h • u := by rw [hu, ← Matrix.mul_assoc, Ac', Matrix.smul_mul]
  have Aq : A * q = q := by rw [hqb, ← Matrix.mul_assoc, hAb]
  obtain ⟨Ai, hAi⟩ : ∃ Ai : Matrix (Fin n) (Fin n) R, Ai = h • p + q + (2:R) • u := ⟨_, rfl⟩
  have AAi : A * Ai = 1 := by
    rw [hAi, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Ap, Aq, Au, smul_smul, smul_smul,
      mul_comm h 2, hh, one_smul, one_smul, hsum]
  have qAi : q * Ai = q := by
    rw [hAi, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, qp, qq, qu, smul_zero, smul_zero,
      zero_add, add_zero]
  have uAi : u * Ai = (2:R) • u := by
    rw [hAi, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, up, uq, uu, smul_zero, zero_add,
      zero_add]

  have νp : ν * p = 0 := by rw [mulp, hνc, Matrix.zero_mul]
  have uν : u * ν = 0 := by rw [hu, Matrix.mul_assoc, hcν, Matrix.mul_zero]
  have νq : p * ν * q = ν * q := by
    have e : ν * q = c * (y * K) := by rw [hqb, ← Matrix.mul_assoc, hνb, Matrix.mul_assoc]
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, pc]
  have qνq : q * ν * q = 0 := by
    rw [Matrix.mul_assoc, ← νq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, qp, Matrix.zero_mul, Matrix.zero_mul]
  obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin n) (Fin n) R, X = p * ν * q := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Matrix (Fin n) (Fin n) R, S = p * ν * u := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Matrix (Fin n) (Fin n) R, Y = q * ν * u := ⟨_, rfl⟩
  have νu : ν * u = S + Y := by
    calc ν * u = (p + q + u) * ν * u := by rw [hsum, Matrix.one_mul]
      _ = S + Y := by
        rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, uν, Matrix.zero_mul, add_zero, hS, hY]
  have hνd : ν = X + S + Y := by
    calc ν = ν * (p + q + u) := by rw [hsum, Matrix.mul_one]
      _ = X + S + Y := by rw [Matrix.mul_add, Matrix.mul_add, νp, zero_add, νu, hX, νq, add_assoc]
  have Xq : X = X * q := by rw [hX, Matrix.mul_assoc (p * ν), qq]
  have pX : X = p * X := by rw [hX, ← Matrix.mul_assoc p (p * ν), ← Matrix.mul_assoc p p, pp]
  have Su : S = S * u := by rw [hS, Matrix.mul_assoc (p * ν), uu]
  have pS : S = p * S := by rw [hS, ← Matrix.mul_assoc p (p * ν), ← Matrix.mul_assoc p p, pp]
  have Yu : Y = Y * u := by rw [hY, Matrix.mul_assoc (q * ν), uu]
  have qY : Y = q * Y := by rw [hY, ← Matrix.mul_assoc q (q * ν), ← Matrix.mul_assoc q q, qq]

  have hadj := adjG_mul s G Gi hG1
  obtain ⟨N, hN0⟩ : ∃ N : Matrix (Fin n) (Fin n) R, N = adjG s G Gi ν := ⟨_, rfl⟩
  have stp : adjG s G Gi p = u := by
    unfold adjG
    rw [hp, hu, _root_.Formalism.UG.cT_mul, _root_.Formalism.UG.cT_mul, hGh, ct_ct s hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Gi G, hG2, Matrix.one_mul]
  have stu : adjG s G Gi u = p := by
    unfold adjG
    rw [hp, hu, _root_.Formalism.UG.cT_mul, _root_.Formalism.UG.cT_mul, hGh, ct_ct s hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Gi G, hG2, Matrix.one_mul]
  have stq : adjG s G Gi q = q := by
    rw [hq, adjG_sub, adjG_sub, adjG_one s G Gi hG2, stp, stu]; abel
  have h1 : (1 + N) * (1 + ν) = 1 := by
    have e : adjG s G Gi (1 + ν) * (1 + ν) = 1 := by
      unfold adjG
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (cT s (1 + ν)), hun, hG2]
    rwa [adjG_add, adjG_one s G Gi hG2, ← hN0] at e
  have hN : N + ν + N * ν = 0 := by
    have e : (1 + N) * (1 + ν) = 1 + (N + ν + N * ν) := by noncomm_ring
    rw [e] at h1
    exact add_eq_left.mp h1
  have Np : N * p = 0 := by
    have e := hadj u ν
    rw [uν, adjG_zero, stu, ← hN0] at e
    exact e.symm
  have qNq : q * N * q = 0 := by
    have e := hadj (q * ν) q
    rw [qνq, adjG_zero, stq, hadj, stq, ← hN0] at e
    rw [Matrix.mul_assoc]; exact e.symm
  have stX : adjG s G Gi X = q * (N * u) := by rw [hX, hadj, hadj, stq, stp, ← hN0]
  have stY : adjG s G Gi Y = p * (N * q) := by rw [hY, hadj, hadj, stu, stq, ← hN0]
  have stS : adjG s G Gi S = p * (N * u) := by rw [hS, hadj, hadj, stu, stp, ← hN0]
  have E1 : p * N * q = -X := by
    have e : p * (N + ν + N * ν) * q = 0 := by rw [hN, Matrix.mul_zero, Matrix.zero_mul]
    have e3 : p * (N * ν) * q = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← νq, ← Matrix.mul_assoc N, ← Matrix.mul_assoc N, Np,
        Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e3, add_zero, ← hX] at e
    exact eq_neg_of_add_eq_zero_left e
  have E2 : q * (N * u) = -Y := by
    have e : q * (N + ν + N * ν) * u = 0 := by rw [hN, Matrix.mul_zero, Matrix.zero_mul]
    have e3 : q * (N * ν) * u = 0 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, νu, hS, hY, Matrix.mul_add, Matrix.mul_add]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc q N p, Np, qNq]
      simp
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e3, add_zero, ← hY, Matrix.mul_assoc q N] at e
    exact eq_neg_of_add_eq_zero_left e
  have E3 : p * (N * u) = X * Y - S := by
    have e : p * (N + ν + N * ν) * u = 0 := by rw [hN, Matrix.mul_zero, Matrix.zero_mul]
    have e3 : p * (N * ν) * u = -(X * Y) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, νu, hS, hY, Matrix.mul_add, Matrix.mul_add]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc p N p, Np, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, zero_add, E1, ← Xq,
        Matrix.neg_mul, Matrix.neg_mul]
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, e3, ← hS, Matrix.mul_assoc p N] at e
    calc p * (N * u) = (p * (N * u) + S + -(X * Y)) + (X * Y - S) := by abel
      _ = X * Y - S := by rw [e, zero_add]

  have z : ∀ {a b : Matrix (Fin n) (Fin n) R}, a * b = 0 → ∀ W, a * (b * W) = 0 := fun h W => by
    rw [← Matrix.mul_assoc, h, Matrix.zero_mul]
  have XX : X * X = 0 := mul_eq_zero_of_proj Xq pX qp
  have XS : X * S = 0 := mul_eq_zero_of_proj Xq pS qp
  have YX : Y * X = 0 := mul_eq_zero_of_proj Yu pX up
  have YY : Y * Y = 0 := mul_eq_zero_of_proj Yu qY uq
  have YS : Y * S = 0 := mul_eq_zero_of_proj Yu pS up
  have SX : S * X = 0 := mul_eq_zero_of_proj Su pX up
  have SY : S * Y = 0 := mul_eq_zero_of_proj Su qY uq
  have SS : S * S = 0 := mul_eq_zero_of_proj Su pS up
  have AX : A * X = (2:R) • X := by rw [pX, ← Matrix.mul_assoc, Ap, Matrix.smul_mul]
  have AY : A * Y = Y := by rw [qY, ← Matrix.mul_assoc, Aq]
  have AS : A * S = (2:R) • S := by rw [pS, ← Matrix.mul_assoc, Ap, Matrix.smul_mul]
  have XAi : X * Ai = X := by rw [Xq, Matrix.mul_assoc, qAi]
  have YAi : Y * Ai = (2:R) • Y := by rw [Yu, Matrix.mul_assoc, uAi, Matrix.mul_smul]
  have SAi : S * Ai = (2:R) • S := by rw [Su, Matrix.mul_assoc, uAi, Matrix.mul_smul]
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) R, M = 1 + X + Y + t • (S + X * Y) := ⟨_, rfl⟩
  obtain ⟨Mi, hMi⟩ : ∃ Mi : Matrix (Fin n) (Fin n) R, Mi = 1 - X - Y + X * Y - t • (S + X * Y) := ⟨_, rfl⟩
  have hM1 : M - 1 = X + Y + t • (S + X * Y) := by rw [hM]; abel
  refine ⟨M, Mi, Ai, cT s c' * G * ν * q, ?_, ?_, AAi, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM, hMi]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, Matrix.mul_assoc, XX, XS, YX, YY, YS, SX, SY, SS, z XX, z XS,
      z YX, z YY, z YS, z SX, z SY, z SS, Matrix.mul_zero, smul_zero]
    module
  · rw [hM, hMi]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, Matrix.mul_assoc, XX, XS, YX, YY, YS, SX, SY, SS, z XX, z XS,
      z YX, z YY, z YS, z SX, z SY, z SS, Matrix.mul_zero, smul_zero]
    module
  · have hsM : adjG s G Gi M = 1 - Y - X + t • (X * Y - S + X * Y) := by
      rw [hM, adjG_add, adjG_add, adjG_add, adjG_one s G Gi hG2, adjG_smul, adjG_add, hadj X Y, stX, stY, stS, hst, ← Matrix.mul_assoc p N q, E1,
        E2, E3, neg_mul_neg]
      abel
    have e : adjG s G Gi M * M = 1 := by
      rw [hsM, hM]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, Matrix.mul_assoc, XX, XS, YX, YY, YS, SX, SY, SS, z XX,
        z XS, z YX, z YY, z YS, z SX, z SY, z SS, Matrix.mul_zero, smul_zero]
      linear_combination (norm := module) ht • (X * Y)
    calc cT s M * G * M = G * (adjG s G Gi M * M) := by
          unfold adjG; simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc G Gi, hG1, Matrix.one_mul]
      _ = G := by rw [e, Matrix.mul_one]
  · have Xc : X * c = 0 := by rw [Xq, Matrix.mul_assoc, qc, Matrix.mul_zero]
    have Yc : Y * c = 0 := by rw [Yu, Matrix.mul_assoc, uc, Matrix.mul_zero]
    have Sc : S * c = 0 := by rw [Su, Matrix.mul_assoc, uc, Matrix.mul_zero]
    rw [hM1]
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_assoc, Xc, Yc, Sc, Matrix.mul_zero, smul_zero, add_zero]
  · have cGX : cT s c * G * X = 0 := by rw [pX, ← Matrix.mul_assoc, cGp, Matrix.zero_mul]
    have cGY : cT s c * G * Y = 0 := by rw [qY, ← Matrix.mul_assoc, cGq, Matrix.zero_mul]
    have cGS : cT s c * G * S = 0 := by rw [pS, ← Matrix.mul_assoc, cGp, Matrix.zero_mul]
    rw [hM1]
    simp only [Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, cGX, cGY, cGS, Matrix.zero_mul, smul_zero,
      add_zero]
  · intro x hx
    have ux : u *ᵥ x = 0 := by rw [hu, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    have Yx : Y *ᵥ x = 0 := by rw [Yu, ← Matrix.mulVec_mulVec, ux, Matrix.mulVec_zero]
    have Sx : S *ᵥ x = 0 := by rw [Su, ← Matrix.mulVec_mulVec, ux, Matrix.mulVec_zero]
    have hXc : X = c * (cT s c' * G * ν * q) := by rw [hX, hp]; simp only [Matrix.mul_assoc]
    rw [hM1, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec x X Y]
    simp only [Yx, Sx, Matrix.mulVec_zero, add_zero, smul_zero]
    rw [hXc, Matrix.mulVec_mulVec]
  · have AMAi : A * M * Ai = 1 + (2:R) • X + (2:R) • Y + (4 * t) • (S + X * Y) := by
      have AXY : A * (X * Y) * Ai = (4:R) • (X * Y) := by
        rw [← Matrix.mul_assoc, AX, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, YAi, Matrix.mul_smul, smul_smul]
        norm_num
      rw [hM, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.add_mul,
        Matrix.add_mul, AAi, AX, AY, Matrix.smul_mul, XAi, YAi, Matrix.mul_smul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.add_mul, AS, Matrix.smul_mul, SAi, AXY]
      module
    rw [AMAi, hMi, hνd]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, Matrix.mul_assoc, XX, XS, YX, YY, YS, SX, SY, SS, z XX, z XS,
      z YX, z YY, z YS, z SX, z SY, z SS, Matrix.mul_zero, smul_zero]
    linear_combination (norm := module) ht • (S + X * Y)
end GlobalTheory.UnipLevi
