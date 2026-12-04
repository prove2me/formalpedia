-- Prove2me | Definitions.hex_f4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesMeanEqGenusMean
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesMeanEqGenusMean
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:03:42.072649+00:00
-- url     : https://prove2.me/theorems/f4624861-4278-56d7-a28f-275addea0275
-- title:
--   Row Lattices Mean Eq Genus Mean
-- statement:
--   Definitions and structural lemmas for Row Lattices Mean Eq Genus Mean, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RowLatticesMeanEqGenusMean.lean

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_0d.hex_a0.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IsomAct
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRepsOfFinite
import Definitions.hex_8a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameMiddleConjugateUnipotentStatement
import Definitions.hex_de.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowBaseLatticesMemSameHermitianGenusStatement
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardMiddleLatticesOverGenusLatticeStatement
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_0d.hex_d2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BalancedHermitianSpace_IsBalancedSpace_eq
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_34.hex_e4.Thm_GlobalTheory_LoopC_RowSplit_mem_orth
import Theorems.hex_a6.hex_76.Thm_GlobalTheory_Mass_CyclicGenus_Cyc_smul_mem
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_20.hex_33.Thm_GlobalTheory_UnivPol_pol_A
import Theorems.hex_8a.hex_2f.Thm_GlobalTheory_UnivPol_pol_L
import Theorems.hex_bc.hex_08.Thm_GlobalTheory_UnivPol_pol_g
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_cf.hex_6b.Thm_GlobalTheory_powGr_mk_eq_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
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


set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.MeanGenus
section Abstract
variable {G A B ι : Type} [Group G] [MulAction G A] [MulAction G B]
end Abstract
section Geometry
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
theorem hT_swap {E : Type} [Field E] [NumberField E] [StarRing E] (S : HSpace E) {x y : S.V}
    (h : S.hT x y = 0) : S.hT y x = 0 := S.herm.eq_iff.1 h
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
theorem mem_orth {U : Submodule D.host.E (hS D).V} {v : (hS D).V} :
    v ∈ orth (hS D) U ↔ ∀ x ∈ U, (hS D).hT x v = 0 := by
  simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker]
theorem mem_orthX {v : (hS D).V} : v ∈ orth (hS D) F0.X ↔ ∀ a, (hS D).hT (F0.e a) v = 0 := by
  rw [mem_orth D]
  constructor
  · intro h a
    exact h _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro h x hx
    have hle : F0.X ≤ LinearMap.ker ((hS D).hT.flip v) :=
      Submodule.span_le.2 (by rintro _ ⟨a, rfl⟩; simpa using h a)
    simpa using hle hx
variable {D F0}
end Geometry
section Standard
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
def cplMap : (D.host.E × ((Fin D.R.rS → D.host.E) × (Fin D.R.rS → D.host.E))) →ₗ[D.host.E] (VS D).V :=
  (LinearMap.toSpanSingleton D.host.E (VS D).V F0.z).coprod
    ((Fintype.linearCombination D.host.E F0.e).coprod (Fintype.linearCombination D.host.E D.sp.hypF))
def decMap : ((D.sp.X 0).V × (D.host.E × ((Fin D.R.rS → D.host.E) × (Fin D.R.rS → D.host.E)))) →ₗ[D.host.E]
    (VS D).V := (D.sp.iXY 0).coprod (cplMap F0)
theorem cplMap_apply (c : D.host.E) (a b : Fin D.R.rS → D.host.E) :
    cplMap F0 (c, a, b) = c • F0.z + (∑ i, a i • F0.e i + ∑ i, b i • D.sp.hypF i) := by
  simp only [cplMap, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, Fintype.linearCombination_apply]
theorem decMap_apply (w : (D.sp.X 0).V) (q) : decMap F0 (w, q) = D.sp.iXY 0 w + cplMap F0 q := rfl
theorem sumMap_apply (w : (D.sp.X 0).V) (c : D.host.E) : sumMap D F0 (w, c) = D.sp.iXY 0 w + c • F0.z := rfl
theorem iota_isom (x y : (D.sp.X 0).V) : (VS D).hT (D.sp.iXY 0 x) (D.sp.iXY 0 y) = (D.sp.X 0).hT x y := D.sp.iXY_isom 0 (by have := D.R.two_le_m; omega) x y
variable {F0} (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
include hz in
theorem definiteInclusion_orthogonal_negativeVector (w : (D.sp.X 0).V) : (VS D).hT (D.sp.iXY 0 w) F0.z = 0 := by
  rw [hz]
  simp [D.sp.zm_orth]
include he in
theorem iota_e (w : (D.sp.X 0).V) (a) : (VS D).hT (D.sp.iXY 0 w) (F0.e a) = 0 := by
  rw [he]
  exact (D.sp.hyp_orthX a w).1
include he in
theorem iota_orth (w : (D.sp.X 0).V) : D.sp.iXY 0 w ∈ orth (hS D) F0.X := (mem_orthX D F0).2 fun a => hT_swap _ (iota_e he w a)
theorem z_orthX : F0.z ∈ orth (hS D) F0.X := (mem_orthX D F0).2 F0.z_orth
include he in
theorem e_dec (j) (w : (D.sp.X 0).V) (c a b) : (VS D).hT (F0.e j) (decMap F0 (w, c, a, b)) = b j := by
  rw [decMap_apply, cplMap_apply]
  have h1 : (VS D).hT (F0.e j) (D.sp.iXY 0 w) = 0 := hT_swap _ (iota_e he w j)
  have h2 : (VS D).hT (F0.e j) F0.z = 0 := F0.z_orth j
  have h3 : ∀ i, (VS D).hT (F0.e j) (F0.e i) = 0 := fun i => F0.e_iso j i
  have h4 : ∀ i, (VS D).hT (F0.e j) (D.sp.hypF i) = if j = i then 1 else 0 := fun i => by
    rw [he]
    exact D.sp.hyp_ef j i
  simp [h1, h2, h3, h4]
include he hz in
theorem z_dec (w : (D.sp.X 0).V) (c a b) : (VS D).hT F0.z (decMap F0 (w, c, a, b)) = c * -T := by
  rw [decMap_apply, cplMap_apply]
  have h1 : (VS D).hT F0.z (D.sp.iXY 0 w) = 0 := hT_swap _ (definiteInclusion_orthogonal_negativeVector hz w)
  have h2 : (VS D).hT F0.z F0.z = -T := F0.z_norm
  have h3 : ∀ i, (VS D).hT F0.z (F0.e i) = 0 := fun i => hT_swap _ (F0.z_orth i)
  have h4 : ∀ i, (VS D).hT F0.z (D.sp.hypF i) = 0 := fun i => by
    rw [hz]
    simp [(D.sp.hyp_orthz i).2]
  simp [h1, h2, h3, h4]
include he hz hT in
theorem dec_bij : Function.Bijective (decMap F0) := by
  have hinj : Function.Injective (decMap F0) := by
    refine (injective_iff_map_eq_zero (decMap F0)).2 ?_
    rintro ⟨w, c, a, b⟩ h0
    have hb : ∀ j, b j = 0 := fun j => by
      have := e_dec he j w c a b
      rw [h0, map_zero] at this
      exact this.symm
    have hc : c = 0 := by
      have := z_dec he hz w c a b
      rw [h0, map_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (neg_ne_zero.2 hT)
    have hb' : b = 0 := funext hb
    subst hb' hc
    rw [decMap_apply, cplMap_apply] at h0
    simp only [zero_smul, Pi.zero_apply, Finset.sum_const_zero, add_zero, zero_add] at h0
    have ha : ∀ j, a j = 0 := fun j => by
      have := congrArg (fun v => (VS D).hT v (D.sp.hypF j)) h0
      have hx : (VS D).hT (D.sp.iXY 0 w) (D.sp.hypF j) = 0 := (D.sp.hyp_orthX j w).2
      have he' : ∀ i, (VS D).hT (F0.e i) (D.sp.hypF j) = if i = j then 1 else 0 := fun i => by
        rw [he]
        exact D.sp.hyp_ef i j
      simpa [hx, he'] using this
    have ha' : a = 0 := funext ha
    subst ha'
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero] at h0
    have hw : w = 0 := (D.sp.X 0).nondeg.1 w fun y => by
      rw [← iota_isom, h0, map_zero, LinearMap.zero_apply]
    subst hw
    rfl
  have hdim : Module.finrank D.host.E ((D.sp.X 0).V × (D.host.E × ((Fin D.R.rS → D.host.E) × (Fin D.R.rS → D.host.E)))) =
      Module.finrank D.host.E (VS D).V := by
    have h1 : Module.finrank D.host.E (D.sp.X 0).V = D.R.N 0 :=
      (D.sp.X 0).rank_eq.trans (D.sp.X_rank 0 (Nat.zero_le _))
    have h2 : Module.finrank D.host.E (VS D).V = D.R.rankY 0 :=
      (D.sp.Y 0).rank_eq.trans (D.sp.Y_rank 0 (Nat.zero_le _))
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fin_fun, h1, h2]
    obtain ⟨j, hj⟩ := D.R.m_even
    have h2m := D.R.two_le_m
    simp only [Ranks.N, Ranks.rankY, Ranks.r, Ranks.rS, zero_mul, add_zero]
    omega
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hinj⟩
include he in
theorem sumMap_orth (p) : sumMap D F0 p ∈ orth (hS D) F0.X := by
  obtain ⟨w, c⟩ := p
  rw [sumMap_apply]
  exact add_mem (iota_orth he w) (Submodule.smul_mem _ c z_orthX)
include he hz hT in
theorem exists_sumMap {v : (VS D).V} (hv : v ∈ orth (hS D) F0.X) : ∃ p, v - sumMap D F0 p ∈ F0.X := by
  obtain ⟨⟨w, c, a, b⟩, rfl⟩ := (dec_bij he hz hT).2 v
  have hb : ∀ j, b j = 0 := fun j => by
    rw [← e_dec he j w c a b]
    exact (mem_orthX D F0).1 hv j
  refine ⟨(w, c), ?_⟩
  have hb' : b = 0 := funext hb
  subst hb'
  rw [decMap_apply, cplMap_apply, sumMap_apply]
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
  have hmem : ∑ i, a i • F0.e i ∈ F0.X := Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (by unfold FlagG.X; exact Submodule.subset_span ⟨i, rfl⟩)
  convert hmem using 1
  abel
include he hz hT in
theorem eq_zero_of_sumMap {p} (hp : sumMap D F0 p ∈ F0.X) : p = 0 := by
  obtain ⟨w, c⟩ := p
  have hX : sumMap D F0 (w, c) ∈ Submodule.span D.host.E (Set.range F0.e) := hp
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (R := D.host.E)).1 hX
  rw [sumMap_apply] at ha
  have h0 : decMap F0 (w, c, -a, 0) = 0 := by
    rw [decMap_apply, cplMap_apply]
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero, add_zero]
    rw [ha]
    abel
  have h1 := (dec_bij he hz hT).1 (h0.trans (map_zero (decMap F0)).symm)
  have hw : w = 0 := congrArg Prod.fst h1
  have hc : c = 0 := congrArg (fun x => x.2.1) h1
  rw [hw, hc]
  rfl
abbrev hat (g : (D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V) :
    ((D.sp.X 0).V × D.host.E) ≃ₗ[D.host.E] ((D.sp.X 0).V × D.host.E) :=
  g.prodCongr (LinearEquiv.refl D.host.E D.host.E)
variable (F0) in

def Induces (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V) (g : (D.sp.X 0).V ≃ₗ[D.host.E] (D.sp.X 0).V) : Prop :=
  ∀ p, γ (sumMap D F0 p) - sumMap D F0 (hat g p) ∈ F0.X
end Standard
section Count
open GlobalTheory.IndefiniteRowSideFullHecke.DiscriminantKernelAutomorphisms GlobalTheory.RowMassCompare
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T}
  (he : F0.e = D.sp.hypE) {t : D.host.E} (hz : F0.z = t • D.sp.zm) (hT : T ≠ 0)
theorem mem_perpS {v : (VS D).V} : v ∈ perpS (VS D) F0.X ↔ v ∈ orth (hS D) F0.X := by
  simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker]
  exact Iff.rfl
theorem mk_eq_mk {x y : perpS (VS D) F0.X} :
    (Submodule.Quotient.mk x : WbQ D F0) = Submodule.Quotient.mk y ↔ x.1 - y.1 ∈ F0.X := by
  rw [Submodule.Quotient.eq]
  exact Iff.rfl
def quotEquiv : ((D.sp.X 0).V × D.host.E) ≃ WbQ D F0 :=
  Equiv.ofBijective (fun p => Submodule.Quotient.mk ⟨sumMap D F0 p, mem_perpS.2 (sumMap_orth he p)⟩) (by
    constructor
    · intro p p' h
      have := mk_eq_mk.1 h
      simp only [← map_sub] at this
      exact sub_eq_zero.1 (eq_zero_of_sumMap he hz hT this)
    · intro c
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      obtain ⟨p, hp⟩ := exists_sumMap he hz hT (mem_perpS.1 x.2)
      exact ⟨p, (mk_eq_mk.2 hp).symm⟩)
variable (D) in

@[reducible] def actW : MulAction (Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT) (LatW D) where
  smul g L := Formalism.HermitianLatticesTheory.gmap g.1 L
  one_smul L := gmap_one' L
  mul_smul g g' L := gmap_mul' g.1 g'.1 L
variable (D) in

@[reducible] def actWE : MulAction (Formalism.HermitianLatticesTheory.isom (D.sp.X 0).hT)
    (Submodule (𝓞 D.host.E) ((D.sp.X 0).V × D.host.E)) where
  smul g L := Formalism.HermitianLatticesTheory.gmap (hat g.1) L
  one_smul L := gmap_one' L
  mul_smul g g' L := gmap_mul' (hat g.1) (hat g'.1) L
end Count
end GlobalTheory.MeanGenus
end


