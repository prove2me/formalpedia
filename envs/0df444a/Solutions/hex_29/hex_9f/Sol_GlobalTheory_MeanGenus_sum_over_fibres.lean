-- Prove2me | solution 1 for GlobalTheory.MeanGenus.sum_over_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:47:55.63483+00:00
-- url     : https://prove2.me/submissions/f0604b5c-33e4-4e7a-b9c3-354c43cbe8cb

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRepsOfFinite
import Definitions.hex_8a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameMiddleConjugateUnipotentStatement
import Definitions.hex_de.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowBaseLatticesMemSameHermitianGenusStatement
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardMiddleLatticesOverGenusLatticeStatement
import Definitions.hex_f4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesMeanEqGenusMean
import Theorems.hex_9a.hex_54.Thm_GlobalTheory_MeanGenus_card_fibre_orbit
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_cd.hex_83.Thm_Formalism_MainNotions_OnePlaceEstimates_GridOK_exists
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.UnivPol.pol_A
attribute [local simp] GlobalTheory.UnivPol.pol_L
attribute [local simp] GlobalTheory.UnivPol.pol_g
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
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


section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Abstract
variable {G A B ι : Type} [Group G] [MulAction G A] [MulAction G B]
private lemma natCast_mul_ofReal_inv_eq_ofReal_inv_of_mul_eq (f s S : ℕ) (hf : f ≠ 0) (h : f * s = S) :
    (f : ℝ≥0∞) * ENNReal.ofReal ((S : ℝ))⁻¹ = ENNReal.ofReal ((s : ℝ))⁻¹ := by
  subst h
  rcases Nat.eq_zero_or_pos s with hs | hs
  · simp [hs]
  · have hf' : (f : ℝ) ≠ 0 := by exact_mod_cast hf
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    push_cast
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hf', one_mul]
end Abstract
section Geometry
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {D F0}
end Geometry
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
end Standard
section Count
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
  (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
end Count
end GlobalTheory.MeanGenus
end
end

set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MeanGenus
variable {G A B ι : Type} [Group G] [MulAction G A] [MulAction G B]
namespace GlobalTheory.MeanGenus
theorem _root_.solution (p : A → B) (hp : ∀ (g : G) a, p (g • a) = g • p a) (𝒜 : Set A)
    (h𝒜 : ∀ (g : G), ∀ a ∈ 𝒜, g • a ∈ 𝒜) (what₂ : Finset ι) (m : ι → A) (hm : ∀ i ∈ what₂, m i ∈ 𝒜)
    (hrow : ∀ a ∈ 𝒜, ∃! i, i ∈ what₂ ∧ ∃ g : G, g • m i = a) (reps : Finset B)
    (hreps : ∀ a ∈ 𝒜, ∃! M, M ∈ reps ∧ ∃ g : G, g • M = p a) (c : ℕ) (hc : c ≠ 0)
    (hcount : ∀ M ∈ reps, {a | a ∈ 𝒜 ∧ p a = M}.ncard = c) (N : B → ℝ≥0∞)
    (hN : ∀ (g : G) M, N (g • M) = N M) :
    ∑ i ∈ what₂, ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ * N (p (m i)) =
      c * ∑ M ∈ reps, ENNReal.ofReal ((Nat.card (MulAction.stabilizer G M) : ℝ))⁻¹ * N M := by
  classical
  by_cases hne : what₂.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hreps0 : reps = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨M, hM⟩
      obtain ⟨a, ha, -⟩ := Set.nonempty_of_ncard_ne_zero (s := {a | a ∈ 𝒜 ∧ p a = M}) (by rw [hcount M hM]; exact hc)
      obtain ⟨i, ⟨hi, -⟩, -⟩ := hrow a ha
      simp [hne] at hi
    simp [hne, hreps0]
  obtain ⟨i0, hi0⟩ := hne
  have : Nonempty B := ⟨p (m i0)⟩
  have : Nonempty ι := ⟨i0⟩
  choose! Mof hMof using fun i (hi : i ∈ what₂) => (hreps (m i) (hm i hi)).exists
  choose! r hr using fun a (ha : a ∈ 𝒜) => (hrow a ha).exists
  have hL : ∑ i ∈ what₂, ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ * N (p (m i)) =
      ∑ i ∈ what₂, ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ * N (Mof i) :=
    Finset.sum_congr rfl fun i hi => by
      obtain ⟨g, hg⟩ := (hMof i hi).2
      rw [← hg, hN]
  have hfib : ∑ i ∈ what₂, ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ * N (Mof i) =
      ∑ M ∈ reps, ∑ i ∈ what₂.filter (fun i => Mof i = M),
        ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ * N (Mof i) :=
    (Finset.sum_fiberwise_of_maps_to (fun i hi => (hMof i hi).1) _).symm
  rw [hL, hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hN' : ∀ i ∈ what₂.filter (fun i => Mof i = M),
      ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ * N (Mof i) =
      ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ * N M := fun i hi => by
    rw [(Finset.mem_filter.1 hi).2]
  rw [Finset.sum_congr rfl hN', ← Finset.sum_mul, ← mul_assoc]
  congr 1
  have hFne : ({a | a ∈ 𝒜 ∧ p a = M} : Set A).ncard ≠ 0 := by rw [hcount M hM]; exact hc
  have hFfin := Set.finite_of_ncard_ne_zero hFne
  have hrow_fib : ∀ i ∈ what₂.filter (fun i => Mof i = M),
      ((Nat.card {a | a ∈ MulAction.orbit G (m i) ∧ p a = M} : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal ((Nat.card (MulAction.stabilizer G M) : ℝ))⁻¹ =
      ENNReal.ofReal ((Nat.card (MulAction.stabilizer G (m i)) : ℝ))⁻¹ := by
    intro i hi
    obtain ⟨hi, hiM⟩ := Finset.mem_filter.1 hi
    obtain ⟨g, hg⟩ := (hMof i hi).2
    rw [hiM] at hg
    have hp0 : p (g⁻¹ • m i) = M := by rw [hp, ← hg, inv_smul_smul]
    have key := card_fibre_orbit p hp (g⁻¹ • m i)
    rw [MulAction.orbit_smul, hp0] at key
    have hs : Nat.card (MulAction.stabilizer G (g⁻¹ • m i)) = Nat.card (MulAction.stabilizer G (m i)) :=
      (Nat.card_congr (MulAction.stabilizerEquivStabilizer (g := g⁻¹) (a := m i) rfl).toEquiv).symm
    rw [hs] at key
    refine natCast_mul_ofReal_inv_eq_ofReal_inv_of_mul_eq _ _ _ ?_ key
    have hsub : ({a | a ∈ MulAction.orbit G (m i) ∧ p a = M} : Set A) ⊆ {a | a ∈ 𝒜 ∧ p a = M} := by
      rintro a ⟨⟨g', rfl⟩, hpa⟩
      exact ⟨h𝒜 g' _ (hm i hi), hpa⟩
    have hfin : ({a | a ∈ MulAction.orbit G (m i) ∧ p a = M} : Set A).Finite := hFfin.subset hsub
    have hmem : g⁻¹ • m i ∈ ({a | a ∈ MulAction.orbit G (m i) ∧ p a = M} : Set A) :=
      ⟨⟨g⁻¹, rfl⟩, hp0⟩
    haveI := hfin.to_subtype
    have : Nonempty ({a | a ∈ MulAction.orbit G (m i) ∧ p a = M} : Set A) := ⟨⟨_, hmem⟩⟩
    exact Nat.card_pos.ne'
  have hB : ∑ i ∈ what₂.filter (fun i => Mof i = M),
      Nat.card {a | a ∈ MulAction.orbit G (m i) ∧ p a = M} = c := by
    rw [← hcount M hM, Set.ncard_eq_toFinset_card _ hFfin,
      Finset.card_eq_sum_card_fiberwise (f := r) (t := what₂.filter (fun i => Mof i = M))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi, hiM⟩ := Finset.mem_filter.1 hi
      symm
      rw [Nat.card_coe_set_eq, ← Set.ncard_coe_finset]
      congr 1
      ext a
      simp only [Finset.coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨ha, hpa⟩, hra⟩
        obtain ⟨-, g, hg⟩ := hr a ha
        rw [hra] at hg
        exact ⟨⟨g, hg⟩, hpa⟩
      · rintro ⟨⟨g, rfl⟩, hpa⟩
        have ha : g • m i ∈ 𝒜 := h𝒜 g _ (hm i hi)
        exact ⟨⟨ha, hpa⟩, (hrow _ ha).unique (hr _ ha) ⟨hi, g, rfl⟩⟩
    · intro a ha
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at ha
      obtain ⟨ha, hpa⟩ := ha
      obtain ⟨hra, g, hg⟩ := hr a ha
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨hra, ?_⟩
      have hma : m (r a) = g⁻¹ • a := eq_inv_smul_iff.2 hg
      exact (hreps (m (r a)) (hm _ hra)).unique (hMof _ hra) ⟨hM, g⁻¹, by rw [hma, hp, hpa]⟩
  rw [← Finset.sum_congr rfl hrow_fib, ← Finset.sum_mul]
  congr 1
  rw [← hB, Nat.cast_sum]
end GlobalTheory.MeanGenus
