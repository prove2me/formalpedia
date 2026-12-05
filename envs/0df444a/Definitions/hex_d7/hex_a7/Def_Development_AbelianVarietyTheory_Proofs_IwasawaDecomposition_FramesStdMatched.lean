-- Prove2me | Definitions.hex_d7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesStdMatched
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesStdMatched
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T23:48:24.721114+00:00
-- url     : https://prove2.me/theorems/d7a7ffe4-687e-5c7d-8bce-e9ae5bc0feee
-- title:
--   Frames Std Matched
-- statement:
--   Definitions and structural lemmas for Frames Std Matched, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FramesStdMatched.lean

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Definitions.hex_71.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_SelfDualFramesExistOfDiagonal
import Definitions.hex_7d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCompatFiniteIsometry
import Definitions.hex_7f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchesParahoricLevels
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_HeckeTrans_swap_unswap
import Theorems.hex_9c.hex_80.Thm_GlobalTheory_HeckeTrans_unswap_swap
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_de.hex_1b.Thm_GlobalTheory_LevTrans_finE_unitary
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_UnitarySplit_ga_ext
import Theorems.hex_9a.hex_49.Thm_GlobalTheory_UnitarySplit_ga_glue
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
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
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
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
set_option synthInstance.maxHeartbeats 200000
namespace GlobalTheory.StdFrameExist
variable {D : D7}
abbrev SI (D : D7) : Subring (Lev.EAf D) := Formalism.L2.Herm.intAf D.host.F D.host.E
section Int
variable {R : Type} [CommRing R] (S : Subring R) {n : ℕ}
def IntM (A : Matrix (Fin n) (Fin n) R) : Prop := ∀ i j, A i j ∈ S
variable {S}
end Int
def kmat {n : ℕ} (κ : Formalism.AUTREP.GAf D.host.E n) : GL (Fin n) (Lev.EAf D) := κ.1
theorem kmat_mul {n : ℕ} (a b : Formalism.AUTREP.GAf D.host.E n) : kmat (a * b) = kmat a * kmat b := rfl
section Lat
variable {V : HSp D}
end Lat
end GlobalTheory.StdFrameExist
namespace GlobalTheory.StdFrameExist
variable {D : D7}
theorem unswap_sg (y : Lev.EAf D) : GlobalTheory.HeckeTrans.unswap D (Formalism.UG.sigR D.sp.cm.sig (Formalism.L2.Herm.Af D.host.F) y) =
    sigR (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.sp.cm.sig (GlobalTheory.HeckeTrans.unswap D y) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
variable (V : HSp D)
theorem unswap_mem (x : GL (Fin V.rank) (Lev.EAf D)) (hx : x ∈ Formalism.L2.DIV.UA D.sp.cm V.gram) :
    Formalism.UG.bc (GlobalTheory.HeckeTrans.unswap D) x ∈ HR (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.sp.cm.sig V.gram := by
  have h : Formalism.UG.cT (Formalism.UG.sigR D.sp.cm.sig (Formalism.L2.Herm.Af D.host.F)) x.1 *
      V.gram.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) * x.1 =
      V.gram.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F)) := hx
  have h2 := congrArg (fun M => Matrix.map M (GlobalTheory.HeckeTrans.unswap D)) h
  simp only [Matrix.map_mul] at h2
  have e1 : (Formalism.UG.cT (Formalism.UG.sigR D.sp.cm.sig (Formalism.L2.Herm.Af D.host.F)) x.1).map (GlobalTheory.HeckeTrans.unswap D) =
      Formalism.UG.cT (sigR (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) D.sp.cm.sig) (x.1.map (GlobalTheory.HeckeTrans.unswap D)) := by
    ext i j
    exact unswap_sg _
  have e2 : (V.gram.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F))).map (GlobalTheory.HeckeTrans.unswap D) =
      JR (F := D.host.F) (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) V.gram := by
    ext i j
    rfl
  rw [e1, e2] at h2
  exact h2
def liftF (x : GL (Fin V.rank) (Lev.EAf D)) (hx : x ∈ Formalism.L2.DIV.UA D.sp.cm V.gram) : GA D V :=
  (GlobalTheory.UnitarySplit.ga_glue V 1 (Formalism.UG.bc (GlobalTheory.HeckeTrans.unswap D) x) (one_mem _) (unswap_mem V x hx)).choose
theorem liftF_mem (x : GL (Fin V.rank) (Lev.EAf D)) (hx : x ∈ Formalism.L2.DIV.UA D.sp.cm V.gram) : liftF V x hx ∈ GfC V :=
  MonoidHom.mem_ker.2 (GlobalTheory.UnitarySplit.ga_glue V 1 (Formalism.UG.bc (GlobalTheory.HeckeTrans.unswap D) x) (one_mem _) (unswap_mem V x hx)).choose_spec.1
theorem finE_liftF (x : GL (Fin V.rank) (Lev.EAf D)) (hx : x ∈ Formalism.L2.DIV.UA D.sp.cm V.gram) : finE V (liftF V x hx) = x := by
  have h := (GlobalTheory.UnitarySplit.ga_glue V 1 (Formalism.UG.bc (GlobalTheory.HeckeTrans.unswap D) x) (one_mem _) (unswap_mem V x hx)).choose_spec.2
  apply Units.ext
  ext i j
  show swapAE D ((finHom V (liftF V x hx)).1 i j) = x.1 i j
  rw [show liftF V x hx = (GlobalTheory.UnitarySplit.ga_glue V 1 (Formalism.UG.bc (GlobalTheory.HeckeTrans.unswap D) x) (one_mem _) (unswap_mem V x hx)).choose from rfl, h]
  exact GlobalTheory.HeckeTrans.swap_unswap _
end GlobalTheory.StdFrameExist
namespace GlobalTheory.StdFrameExist
variable {D : D7}
abbrev sgA (D : D7) : Lev.EAf D →+* Lev.EAf D := Formalism.UG.sigR D.sp.cm.sig (Formalism.L2.Herm.Af D.host.F)
abbrev gA (V : HSp D) : Matrix (Fin V.rank) (Fin V.rank) (Lev.EAf D) :=
  V.gram.map (Formalism.UG.inclE (F := D.host.F) (Formalism.L2.Herm.Af D.host.F))
theorem conjAL_eq (y : ReciprocityTheory.Aut.AL D.host.E) : ReciprocityTheory.Aut.conjAL D.host.E y = sgA D y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]
theorem conjT_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) (Lev.EAf D)) :
    ReciprocityTheory.Aut.conjT (ReciprocityTheory.Aut.conjAL D.host.E) M = Formalism.UG.cT (sgA D) M := by
  ext i j
  exact conjAL_eq _
theorem cT_kmat {n : ℕ} (κ : Formalism.AUTREP.GAf D.host.E n) : Formalism.UG.cT (sgA D) (kmat κ).1 * (kmat κ).1 = 1 := by
  have h : (kmat κ).1 * ReciprocityTheory.Aut.conjT (ReciprocityTheory.Aut.conjAL D.host.E) (kmat κ).1 = 1 := κ.2
  rw [conjT_eq] at h
  exact mul_eq_one_comm.1 h
theorem mem_GA {n : ℕ} (x : GL (Fin n) (Lev.EAf D)) (h : Formalism.UG.cT (sgA D) x.1 * x.1 = 1) :
    (x : GL (Fin n) (ReciprocityTheory.Aut.AL D.host.E)) ∈ ReciprocityTheory.Aut.GA D.host.E n := by
  show x.1 * ReciprocityTheory.Aut.conjT (ReciprocityTheory.Aut.conjAL D.host.E) x.1 = 1
  rw [conjT_eq]
  exact mul_eq_one_comm.1 h
variable (V : HSp D) (γ : GL (Fin V.rank) (Lev.EAf D))
def IsOrthF : Prop := Formalism.UG.cT (sgA D) γ.1 * gA V * γ.1 = 1
variable {V γ}
theorem cT_inv_mul (h : IsOrthF V γ) : Formalism.UG.cT (sgA D) (γ⁻¹).1 * (γ⁻¹).1 = gA V := by
  have h1 : Formalism.UG.cT (sgA D) (γ⁻¹).1 * Formalism.UG.cT (sgA D) γ.1 = 1 := by
    rw [← Formalism.UG.cT_mul, Units.mul_inv, Formalism.UG.cT_one]
  calc Formalism.UG.cT (sgA D) (γ⁻¹).1 * (γ⁻¹).1
      = Formalism.UG.cT (sgA D) (γ⁻¹).1 * (Formalism.UG.cT (sgA D) γ.1 * gA V * γ.1) * (γ⁻¹).1 := by
        rw [h, Matrix.mul_one]
    _ = (Formalism.UG.cT (sgA D) (γ⁻¹).1 * Formalism.UG.cT (sgA D) γ.1) * gA V * (γ.1 * (γ⁻¹).1) := by
        simp only [Matrix.mul_assoc]
    _ = gA V := by rw [h1, Units.mul_inv, Matrix.one_mul, Matrix.mul_one]
theorem conj_mem (h : IsOrthF V γ) (κ : Formalism.AUTREP.GAf D.host.E V.rank) :
    γ * kmat κ * γ⁻¹ ∈ Formalism.L2.DIV.UA D.sp.cm V.gram := by
  show Formalism.UG.cT (sgA D) (γ * kmat κ * γ⁻¹).1 * gA V * (γ * kmat κ * γ⁻¹).1 = gA V
  rw [Units.val_mul, Units.val_mul, Formalism.UG.cT_mul, Formalism.UG.cT_mul]
  calc _ = Formalism.UG.cT (sgA D) (γ⁻¹).1 * (Formalism.UG.cT (sgA D) (kmat κ).1 * (Formalism.UG.cT (sgA D) γ.1 * gA V * γ.1) * (kmat κ).1) *
        (γ⁻¹).1 := by simp only [Matrix.mul_assoc]
    _ = gA V := by rw [h, Matrix.mul_one, cT_kmat, Matrix.mul_one, cT_inv_mul h]
variable (V γ)
def psiF (h : IsOrthF V γ) (κ : Formalism.AUTREP.GAf D.host.E V.rank) : GA D V :=
  liftF V (γ * kmat κ * γ⁻¹) (conj_mem h κ)
variable {V γ}
theorem finE_psiF (h : IsOrthF V γ) (κ : Formalism.AUTREP.GAf D.host.E V.rank) : finE V (psiF V γ h κ) = γ * kmat κ * γ⁻¹ :=
  finE_liftF V _ _
theorem psiF_mem (h : IsOrthF V γ) (κ : Formalism.AUTREP.GAf D.host.E V.rank) : psiF V γ h κ ∈ GfC V :=
  liftF_mem V _ _
theorem ext_GfC {g g' : GA D V} (hg : g ∈ GfC V) (hg' : g' ∈ GfC V) (e : finE V g = finE V g') : g = g' := by
  refine GlobalTheory.UnitarySplit.ga_ext V ((MonoidHom.mem_ker.1 hg).trans (MonoidHom.mem_ker.1 hg').symm) ?_
  apply Units.ext
  ext i j
  have := congrArg (fun x : GL (Fin V.rank) (Lev.EAf D) => GlobalTheory.HeckeTrans.unswap D (x.1 i j)) e
  exact (GlobalTheory.HeckeTrans.unswap_swap _).symm.trans (this.trans (GlobalTheory.HeckeTrans.unswap_swap _))
variable (V γ)
def rowPsi (h : IsOrthF V γ) : principalLevelFrame.RowPsi V V.rank where
  ψ := MonoidHom.mk' (psiF V γ h) fun a b => by
    refine ext_GfC (psiF_mem h _) (mul_mem (psiF_mem h _) (psiF_mem h _)) ?_
    rw [map_mul, finE_psiF, finE_psiF, finE_psiF, kmat_mul]
    group
  inj := fun a b hab => by
    have e := congrArg (finE V) hab
    simp only [MonoidHom.mk'_apply, finE_psiF] at e
    have e2 : kmat a = kmat b := mul_left_cancel (mul_right_cancel e)
    exact Subtype.ext e2
  into := fun κ => psiF_mem h κ
  onto := fun g hg => by
    have hx := GlobalTheory.LevTrans.finE_unitary V g
    have hM : Formalism.UG.cT (sgA D) (finE V g).1 * gA V * (finE V g).1 = gA V := hx
    let κ0 : GL (Fin V.rank) (Lev.EAf D) := γ⁻¹ * finE V g * γ
    have hk : Formalism.UG.cT (sgA D) κ0.1 * κ0.1 = 1 := by
      show Formalism.UG.cT (sgA D) (γ⁻¹ * finE V g * γ).1 * (γ⁻¹ * finE V g * γ).1 = 1
      rw [Units.val_mul, Units.val_mul, Formalism.UG.cT_mul, Formalism.UG.cT_mul]
      calc _ = Formalism.UG.cT (sgA D) γ.1 * (Formalism.UG.cT (sgA D) (finE V g).1 *
            (Formalism.UG.cT (sgA D) (γ⁻¹).1 * (γ⁻¹).1) * (finE V g).1) * γ.1 := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [cT_inv_mul h, hM]; exact h
    refine ⟨⟨κ0, mem_GA κ0 hk⟩, ext_GfC (psiF_mem h _) hg ?_⟩
    show finE V (psiF V γ h _) = _
    rw [finE_psiF]
    show γ * (γ⁻¹ * finE V g * γ) * γ⁻¹ = _
    group
end GlobalTheory.StdFrameExist
namespace GlobalTheory.StdFrameExist
variable {D : D7}
section Std
variable {V : HSp D} {γ : GL (Fin V.rank) (Lev.EAf D)}
end Std
section Match
variable {Y W : HSp D} {n : ℕ}
def eqvF (P : principalLevelFrame.RowPsi Y n) : Formalism.AUTREP.GAf D.host.E n ≃* GfC Y :=
  MulEquiv.ofBijective (P.ψ.codRestrict (GfC Y) P.into)
    ⟨fun a b hab => P.inj (congrArg Subtype.val hab), fun g => by
      obtain ⟨h, hh⟩ := P.onto g.1 g.2
      exact ⟨h, Subtype.ext hh⟩⟩
variable (PY : principalLevelFrame.RowPsi Y n) (PW : principalLevelFrame.RowPsi W n)
def transF : GfC Y →* GfC W := (eqvF PW).toMonoidHom.comp (eqvF PY).symm.toMonoidHom
end Match
end GlobalTheory.StdFrameExist
end


