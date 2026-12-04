-- Prove2me | Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
-- name    : Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T08:20:01.095612+00:00
-- url     : https://prove2.me/theorems/82a03366-f714-5f41-a971-e9c29ff1f87d
-- title:
--   To Units Comp To Circle
-- statement:
--   Definitions and structural lemmas for To Units Comp To Circle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/ToUnitsCompToCircle.lean

import Mathlib
import Definitions.hex_5f.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConjTupRefl
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_18.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaWeightArithmeticAtPlaceProof
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_12.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeCharSplitSupportedEqProdResidue
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_86.hex_06.Thm_GlobalTheory_AdIdem_idempotent_mem_intAE
import Theorems.hex_dc.hex_1b.Thm_GlobalTheory_CharTransport_map_loc
import Theorems.hex_8f.hex_fb.Thm_GlobalTheory_ExportSeries_SplitSet_isIdemAt
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_19.hex_77.Thm_GlobalTheory_IdemRes_resS_idem_eq_one
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ff.hex_bc.Thm_GlobalTheory_PairWeightArith_arithAt
import Theorems.hex_ca.hex_69.Thm_GlobalTheory_PairWeightArith_lam_eq
import Theorems.hex_29.hex_71.Thm_GlobalTheory_PlaceDatum_finPart_mem_of_toEAf
import Theorems.hex_fd.hex_d9.Thm_GlobalTheory_PlaceVec_idemSum_infPart
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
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
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10
import Theorems.hex_54.hex_87.Thm_P2M_Formalism_L2_PjFree_regular__int_f20b464cd2c4
import Theorems.hex_4f.hex_b3.Thm_P2M_Formalism_L2_Pj_regular__int_b2f6c2b2cf1a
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
import Theorems.hex_9c.hex_a4.Thm_UpperTheory_MUQ_int
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ConjTwist
open GlobalTheory.ExportSeries
open GlobalTheory.IndefiniteRowSideFullHecke.InfinityTypes (pS qS aP aM dShift)
section Wt
variable (D : D7) (i : Fin D.R.m)
def liftC (τ : D.what₂.Tau) : ℤ := ⌊dShift D i τ⌋
def liftWeight : Weight D (Vc D i).rank where
  p := pS D i
  q := qS D i
  ap := aP D i
  am := aM D i
  c := liftC D i
  lam := lamV D i
theorem liftWeight_good : (liftWeight D i).Good where
  le τ := by
    obtain ⟨h1, h2⟩ := (GlobalTheory.PairWeightArith.arithAt D i τ).rank
    change pS D i τ + qS D i τ ≤ _
    omega
  lam_eq τ a := by
    have h := GlobalTheory.PairWeightArith.arithAt D i τ
    obtain ⟨h1, h2⟩ := h.rank
    obtain ⟨z, hz⟩ := h.d_int
    have h3 := h.coef_eq a
    have ha := a.2
    have hc : liftC D i τ = z := by rw [liftC, hz, Int.floor_intCast]
    rw [hz] at h3
    have h4 : (lamV D i τ).w a = GlobalTheory.IndefiniteRowSideFullHecke.InfinityTypes.thetaWt D i τ a + z := by exact_mod_cast h3
    change (lamV D i τ).w a = (if a.val < pS D i τ then (aP D i τ a : ℤ) else
      if (Vc D i).rank - qS D i τ ≤ a.val then -(aM D i τ ((Vc D i).rank - 1 - a) : ℤ) else 0) + liftC D i τ
    rw [h4, hc, GlobalTheory.IndefiniteRowSideFullHecke.InfinityTypes.thetaWt]
    congr 1
    by_cases k1 : a.val < pS D i τ
    · rw [if_pos k1, if_pos k1]
    · rw [if_neg k1, if_neg k1]
      by_cases k2 : a.val < pS D i τ + D.R.t
      · rw [if_pos k2, if_neg (by omega)]
      · rw [if_neg k2, if_pos (by omega)]
        congr 3
        omega
end Wt
section Res
variable {D : D7}
theorem map_loc {M N : Type} [CommRing M] [CommRing N] (f : M →+* N) (e a : M) :
    f (1 + e * (a - 1)) = 1 + f e * (f a - 1) := by
  rw [map_add, map_mul, map_sub, map_one]
structure IsLocUnit (PP : Pl D.host.E) (u : (kP PP)ˣ) (x : (AE D)ˣ) : Prop where
  off : (1 - idemAt PP) * (x : AE D) = 1 - idemAt PP
  inf : infPart D (x : AE D) = 1
  int : finPart D (x : AE D) ∈ intAE D
  int' : finPart D ((x⁻¹ : (AE D)ˣ) : AE D) ∈ intAE D
  res : ∃ hx : toEAf D (x : AE D) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E, resS D.host.F PP ⟨_, hx⟩ = u
set_option maxHeartbeats 800000 in

theorem exists_isLocUnit {PP : Pl D.host.E} (h : Formalism.L2.NTheta.IsIdemAt (idemAt PP) PP) (u : (kP PP)ˣ) :
    ∃ x : (AE D)ˣ, IsLocUnit PP u x := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (u : kP PP)
  have := PP.isPrime
  have haP : a ∉ PP.asIdeal := fun h0 => u.ne_zero (ha ▸ Ideal.Quotient.eq_zero_iff_mem.2 h0)
  have ha1 : a ≠ 0 := fun h0 => haP (h0 ▸ zero_mem _)
  have ha0 : (a : D.host.E) ≠ 0 := fun h0 => ha1 (RingOfIntegers.coe_eq_zero_iff.1 h0)
  have hinf : infPart D (idemAt PP) = 0 :=
    GlobalTheory.PlaceVec.idemSum_infPart (P := {PP}) ⟨⟨idemAt, by simpa using h, by simp⟩, h.1.2.1⟩
  have hai : finPart D (idemAt PP * incA D ((a : D.host.E)⁻¹)) ∈ intAE D := by
    by_contra k
    exact haP ((h.2 a ha1).2 k)
  obtain ⟨hi, h1⟩ := GlobalTheory.IdemRes.resS_idem_eq_one D _ PP h
  have he : idemAt PP * idemAt PP = idemAt PP := h.1.1
  have hm : incA D (a : D.host.E) * incA D ((a : D.host.E)⁻¹) = 1 := by
    rw [← RingHom.map_mul, mul_inv_cancel₀ ha0, RingHom.map_one]
  have hb : toEAf D (incA D (a : D.host.E)) = ((oToS D.host.F D.host.E a : Formalism.L2.Herm.intAf D.host.F D.host.E) : EAf D) := rfl
  generalize incA D (a : D.host.E) = b at hm hb
  generalize incA D ((a : D.host.E)⁻¹) = b' at hm hai
  have hmul : (1 + idemAt PP * (b - 1)) * (1 + idemAt PP * (b' - 1)) = 1 := by
    linear_combination (b - 1) * (b' - 1) * he + idemAt PP * hm
  have hv : toEAf D (1 + idemAt PP * (b - 1)) =
      ((1 + ⟨_, hi⟩ * (oToS D.host.F D.host.E a - 1) : Formalism.L2.Herm.intAf D.host.F D.host.E) : EAf D) := by
    rw [map_loc, hb]
    rfl
  have hx : toEAf D (1 + idemAt PP * (b - 1)) ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by
    rw [hv]
    exact Subtype.property _
  refine ⟨⟨_, _, hmul, by rw [mul_comm]; exact hmul⟩, ?_, ?_, GlobalTheory.PlaceDatum.finPart_mem_of_toEAf hx, ?_, hx, ?_⟩
  · change (1 - idemAt PP) * (1 + idemAt PP * (b - 1)) = _
    linear_combination (1 - b) * he
  · change infPart D (1 + idemAt PP * (b - 1)) = 1
    rw [map_loc, hinf, zero_mul, add_zero]
  · change finPart D (1 + idemAt PP * (b' - 1)) ∈ intAE D
    have e1 : finPart D (1 + idemAt PP * (b' - 1)) = finPart D (1 - idemAt PP) + finPart D (idemAt PP * b') := by
      rw [← RingHom.map_add]
      congr 1
      ring
    rw [e1]
    refine add_mem (GlobalTheory.AdIdem.idempotent_mem_intAE D _ ?_) hai
    rw [← RingHom.map_mul]
    congr 1
    linear_combination he
  · have e2 : (⟨_, hx⟩ : Formalism.L2.Herm.intAf D.host.F D.host.E) = 1 + ⟨_, hi⟩ * (oToS D.host.F D.host.E a - 1) :=
      Subtype.ext hv
    refine (congrArg (resS D.host.F PP) e2).trans ?_
    rw [map_loc, h1, resS_oToS, ha]
    ring
theorem IsLocUnit.eq {M : Type} [CommGroup M] {χ : (AE D)ˣ →* M} {PP : Pl D.host.E} {c : (kP PP)ˣ →* M}
    (h : IsResAt χ PP c) {u : (kP PP)ˣ} {x : (AE D)ˣ} (hx : IsLocUnit PP u x) : χ x = c u :=
  hx.res.elim fun h2 h3 => h x hx.off h2 u h3
def toCircle {M : Type} [Group M] [Finite M] (c : M →* ℂˣ) : M →* Circle where
  toFun u := ⟨((c u : ℂˣ) : ℂ), mem_sphere_zero_iff_norm.2 (Complex.norm_eq_one_of_pow_eq_one (n := Nat.card M)
    (by rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]) Nat.card_pos.ne')⟩
  map_one' := Circle.ext (by simp)
  map_mul' u v := Circle.ext (congrArg Units.val (map_mul c u v))
@[simp] theorem coe_toCircle {M : Type} [Group M] [Finite M] (c : M →* ℂˣ) (u : M) :
    ((toCircle c u : Circle) : ℂ) = ((c u : ℂˣ) : ℂ) := rfl
end Res
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
structure BaseOf (B : Base (Vc D i) (Wc D i)) : Prop where
  ψ : B.F.ψ = R.ψ
  θ : B.F.θ = R.θ
  sT : B.F.sT = cart (R.MW i (sg0 D A))
  BS : ∀ τ, (B.F.BS τ).val = R.BV i τ
  BT : B.F.BT = onb (R.MW i (sg0 D A))
  ΛS : B.F.ΛS = R.ΛV i
  ΛT : B.F.ΛT = R.ΛW i
  βS : B.F.βS = R.βV i
  βT : B.F.βT = R.βW i
  vac : B.F.f₀ = R.vacP i
  Pg : B.G.Pg = R.Pg
  mu0 : B.mu0 = R.mu0 ((i : ℕ) + 1)
  eta : B.eta = R.eta
  lam : B.w.lam = lamV D i
  delta : B.w.delta (Wc D i).rank = RealDat.Delta i

  p : B.w.p = pS D i
  q : B.w.q = qS D i

  c : B.w.c = liftC D i
variable {i}
open Classical in

def IsTupOf (B : Base (Vc D i) (Wc D i)) (ψ : Twist D Circle) (t : T0) : Prop :=
  R.xi t = B.de.chi * ψ.chi ∧ R.Q t = B.de.Q ∪ ψ.Q
def ConjChar (τ : ℂ ≃+* ℂ) (ψ ψ' : Twist D Circle) : Prop :=
  ψ'.Q = ψ.Q ∧ ∀ x, ((ψ'.chi x : Circle) : ℂ) = τ ((ψ.chi x : Circle) : ℂ)
def FixDat {S T : HSp D} (B : Base S T) (τ : ℂ ≃+* ℂ) : Prop :=
  (∀ x, τ ((B.de.chi x : Circle) : ℂ) = ((B.de.chi x : Circle) : ℂ)) ∧
    (∀ p, τ ((B.G.P.chi p : ℂˣ) : ℂ) = ((B.G.P.chi p : ℂˣ) : ℂ)) ∧
    ∀ PP ∈ B.G.Pg, ∀ u, τ ((B.G.mu PP u : Circle) : ℂ) = ((B.G.mu PP u : Circle) : ℂ)
theorem ConjChar.symm {τ : ℂ ≃+* ℂ} {ψ ψ' : Twist D Circle} (h : ConjChar τ ψ ψ') : ConjChar τ.symm ψ' ψ :=
  ⟨h.1.symm, fun x => by rw [h.2, RingEquiv.symm_apply_apply]⟩
theorem FixDat.symm {S T : HSp D} {B : Base S T} {τ : ℂ ≃+* ℂ} (h : FixDat B τ) : FixDat B τ.symm :=
  ⟨fun x => τ.symm_apply_eq.2 (h.1 x).symm, fun p => τ.symm_apply_eq.2 (h.2.1 p).symm,
    fun PP hPP u => τ.symm_apply_eq.2 (h.2.2 PP hPP u).symm⟩
theorem ConjChar.res {τ : ℂ ≃+* ℂ} {ψ ψ' : Twist D Circle} (h : ConjChar τ ψ ψ') (hψ : ψ.Good) (hψ' : ψ'.Good)
    {PP : Pl D.host.E} (hPP : PP ∈ ψ.Q) (u : (kP PP)ˣ) : ((ψ'.res PP u : Circle) : ℂ) = τ ((ψ.res PP u : Circle) : ℂ) := by
  obtain ⟨x, hx⟩ := exists_isLocUnit (hψ.split.isIdemAt hPP) u
  rw [← hx.eq (hψ.res PP hPP), ← hx.eq (hψ'.res PP (h.1 ▸ hPP)), h.2]
variable {R}
namespace BaseOf
variable {B : Base (Vc D i) (Wc D i)} (h : BaseOf R i B)
include h
theorem mu_mul {ψ : Twist D Circle} {t : T0} (ht : IsTupOf R B ψ t) : B.mu * ψ.chi = R.toLevCh.mu t ((i : ℕ) + 1) := by
  rw [Base.mu, h.mu0, mul_assoc, ← ht.1]
  rfl
theorem isWeil (hω : R.thP_ωP) {ψ : Twist D Circle} {t : T0} (ht : IsTupOf R B ψ t) : B.IsWeil ψ.chi (R.ωP i t) := by
  rw [Base.IsWeil, h.mu_mul ht, h.ψ, h.eta]
  exact hω i t
end BaseOf
variable (R)
def tupTwist (t : T0) : Twist D Circle := ⟨R.Q t, R.xi t, fun PP => toCircle (R.xiR t PP)⟩
theorem isUnit_of_isONBasis {k p : ℕ} {J s B : Matrix (Fin k) (Fin k) ℂ} (h : IsONBasis J s B p) : IsUnit B := by
  obtain ⟨ε, h1, h2, -⟩ := h
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h0
  have := congrArg Matrix.det h2
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_diagonal] at this
  obtain ⟨a, -, ha⟩ := Finset.prod_eq_zero_iff.1 this.symm
  rcases h1 a with k | k <;> simp [k.1] at ha
variable (i) in

def baseAt (hB : R.models_BV) (δ : Twist D Circle) (P : LevelP R.Pg (Wc D i).rank ℂ) : Base (Vc D i) (Wc D i) where
  hr := (rank_Wc i).trans_le (r_le_V i)
  F := ⟨R.ψ, R.θ, cart (R.MW i (sg0 D A)), fun τ => (isUnit_of_isONBasis (hB i τ)).unit, onb (R.MW i (sg0 D A)),
    R.ΛV i, R.ΛW i, R.βV i, R.βW i, R.vacP i⟩
  G := ⟨R.Pg, P, fun PP => toCircle (R.chi ((i : ℕ) + 1) PP)⁻¹⟩
  de := δ
  w := liftWeight D i
  mu0 := R.mu0 ((i : ℕ) + 1)
  eta := R.eta
theorem baseOf_baseAt (hB : R.models_BV) (δ : Twist D Circle) (P : LevelP R.Pg (Wc D i).rank ℂ) :
    BaseOf R i (baseAt R i hB δ P) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem isTupOf_baseAt (hB : R.models_BV) (t₀ : T0) (P : LevelP R.Pg (Wc D i).rank ℂ) :
    IsTupOf R (baseAt R i hB (tupTwist R t₀) P) (Twist.triv Circle ∅) t₀ :=
  ⟨(mul_one _).symm, by classical exact (Finset.union_empty _).symm.trans (by congr)⟩
example (hB : R.models_BV) (hω : R.thP_ωP) (t₀ : T0) (P : LevelP R.Pg (Wc D i).rank ℂ) :
    (baseAt R i hB (tupTwist R t₀) P).IsWeil 1 (R.ωP i t₀) :=
  (baseOf_baseAt R hB _ P).isWeil hω (isTupOf_baseAt R hB t₀ P)
example (ψ : Twist D Circle) : ConjChar (starRingAut : ℂ ≃+* ℂ) ψ ⟨ψ.Q, ψ.chi⁻¹, fun PP => (ψ.res PP)⁻¹⟩ :=
  ⟨rfl, fun x => Circle.coe_inv_eq_conj (ψ.chi x)⟩
example (τ : D.what₂.Tau) (a : Fin (Vc D i).rank) (h1 : pS D i τ ≤ a.val) (h2 : a.val + qS D i τ < (Vc D i).rank) :
    (lamV D i τ).w a = liftC D i τ := by
  have h := (liftWeight_good D i).lam_eq τ a
  rw [if_neg (show ¬ a.val < (liftWeight D i).p τ from not_lt.2 h1),
    if_neg (show ¬ (Vc D i).rank - (liftWeight D i).q τ ≤ a.val from by change ¬ _ - qS D i τ ≤ _; omega), zero_add] at h
  exact h
end GlobalTheory.ConjTwist


