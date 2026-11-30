-- Prove2me | Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
-- name    : Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:23:18.079246+00:00
-- url     : https://prove2.me/theorems/c1b5e35d-2d6e-56b4-854a-53fd1eb01b2b
-- title:
--   Witt Decomp Sympl Incl Isotropic Incl Anisotropic
-- statement:
--   Definitions and structural lemmas for Witt Decomp Sympl Incl Isotropic Incl Anisotropic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/TwistedInnerProducts/WittDecompSymplInclIsotropicInclAnisotropic.lean

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_c8.hex_bb.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedBessel
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_de.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ComplexEmbeddingHermitianQuadrupleSum
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNormaliseMeanSquareOfCocompact
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_f6.hex_55.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ContinuousResTSymm
import Definitions.hex_4d.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompProjAnisotropicAnisotropicEmbedding
import Definitions.hex_b7.hex_83.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittHyperbolicAnisotropicCommuteLevi
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_79.hex_20.Thm_GlobalTheory_MixModel_HypDec_giA_eq
import Theorems.hex_e5.hex_9a.Thm_GlobalTheory_MixModel_OrthDec_giA_eq
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_51.hex_b1.Thm_GlobalTheory_MixModel_hO_eq_trace
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_d3.hex_c4.Thm_GlobalTheory_MixModel_symplOH_eq
import Theorems.hex_7d.hex_c3.Thm_GlobalTheory_MixModel_symplOH_zero_left
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_OrientedHeis_symplOH_add_left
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
import Theorems.hex_a1.hex_e1.Thm_P2M_Formalism_BasicNotions_Examples__star_isIntegral_8bceb60418dc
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.MixModel
variable {D : D7}
def pairS (T : HSp D) {ρ : ℕ} (x x' : Mx D T.rank ρ) : AE D := (adj x' ⬝ (gA T ⬝ x)).trace
def pairT (S : HSp D) {ρ : ℕ} (ξ η : Mx D ρ S.rank) : AE D := (giA S ⬝ (adj η ⬝ ξ)).trace
namespace HypDec
section Source
variable {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (T : HSp D)
def extX : Mx D T.rank ρ →+ WO S T where
  toFun x := x ⬝ d.pX
  map_zero' := Matrix.zero_mul _
  map_add' _ _ := Matrix.add_mul _ _ _
def extY : Mx D T.rank ρ →+ WO S T where
  toFun x := x ⬝ d.pY
  map_zero' := Matrix.zero_mul _
  map_add' _ _ := Matrix.add_mul _ _ _
def ext0 : WO S₀ T →+ WO S T where
  toFun w := w ⬝ d.p0
  map_zero' := Matrix.zero_mul _
  map_add' _ _ := Matrix.add_mul _ _ _
theorem extX_apply (x : Mx D T.rank ρ) : d.extX T x = x ⬝ d.pX := rfl
theorem extY_apply (x : Mx D T.rank ρ) : d.extY T x = x ⬝ d.pY := rfl
theorem matrixExtendByZero_apply (w : WO S₀ T) : d.ext0 T w = w ⬝ d.p0 := rfl
def coordS : WO S T ≃+ Mx D T.rank ρ × WO S₀ T × Mx D T.rank ρ where
  toFun w := (w ⬝ d.jX, w ⬝ d.j0, w ⬝ d.jY)
  invFun p := d.extX T p.1 + d.ext0 T p.2.1 + d.extY T p.2.2
  left_inv w := by
    simp only [extX_apply, extY_apply, matrixExtendByZero_apply, Matrix.mul_assoc]
    rw [← Matrix.mul_add, ← Matrix.mul_add, sum_eq_one, Matrix.mul_one]
  right_inv p := by
    simp only [extX_apply, extY_apply, matrixExtendByZero_apply, Matrix.add_mul, Matrix.mul_assoc, pX_jX, pX_j0, pX_jY, pY_jX, pY_j0,
      pY_jY, p0_jX, p0_j0, p0_jY, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
  map_add' x y := Prod.ext (Matrix.add_mul _ _ _) (Prod.ext (Matrix.add_mul _ _ _) (Matrix.add_mul _ _ _))
theorem hO_coordS (w w' : WO S T) : hO S T w w' =
    pairS T (w ⬝ d.jX) (w' ⬝ d.jY) + hO S₀ T (w ⬝ d.j0) (w' ⬝ d.j0) + pairS T (w ⬝ d.jY) (w' ⬝ d.jX) := by
  simp only [hO_eq_trace, pairS, adj_mul]
  rw [d.giA_eq, Matrix.add_mul, Matrix.add_mul, trace_add, trace_add, Matrix.mul_assoc, trace_mul_comm,
    Matrix.mul_assoc d.j0, trace_mul_comm d.j0, Matrix.mul_assoc d.jY, trace_mul_comm d.jY]
  simp only [Matrix.mul_assoc]
theorem hO_ext (x x' y y' : Mx D T.rank ρ) (w w' : WO S₀ T) :
    hO S T (d.extX T x + d.ext0 T w + d.extY T y) (d.extX T x' + d.ext0 T w' + d.extY T y') =
      pairS T x y' + hO S₀ T w w' + pairS T y x' := by
  rw [d.hO_coordS]
  simp only [extX_apply, extY_apply, matrixExtendByZero_apply, Matrix.add_mul, Matrix.mul_assoc, pX_jX, pX_j0, pX_jY, pY_jX, pY_j0,
    pY_jY, p0_jX, p0_j0, p0_jY, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add]
theorem wittDecomp_sympl_extDual_extAnisotropic (y : Mx D T.rank ρ) (w : WO S₀ T) : symplOH S T (d.extY T y) (d.ext0 T w) = 0 := by
  have h := d.hO_ext T 0 0 y 0 0 w
  simp only [map_zero, zero_add, add_zero, pairS, hO_eq_trace S₀, adj_zero, Matrix.mul_zero, Matrix.zero_mul,
    trace_zero] at h
  rw [symplOH_eq, h, map_zero]
theorem wittDecomp_sympl_extIsotropic_extAnisotropic (x : Mx D T.rank ρ) (w : WO S₀ T) : symplOH S T (d.extX T x) (d.ext0 T w) = 0 := by
  have h := d.hO_ext T x 0 0 0 0 w
  simp only [map_zero, zero_add, add_zero, pairS, hO_eq_trace S₀, adj_zero, Matrix.mul_zero, Matrix.zero_mul,
    trace_zero] at h
  rw [symplOH_eq, h, map_zero]
def qS (c : skewA D ρ) (x : Mx D T.rank ρ) : AF D.host.F := symplOH S T (d.extX T x) (d.extY T (x ⬝ c.1))
def mixS (ψ : AddChar (AF D.host.F) ℂ) (μ : Measure (Mx D T.rank ρ)) (𝓕 : Set (Mx D T.rank ρ)) (f : WO S T → ℂ)
    (x : Mx D T.rank ρ) : WO S₀ T → ℂ := fun w₀ =>
  ∫ a in 𝓕, heisO ψ S T (d.extY T a) (heisO ψ S T (d.extX T x) (heisO ψ S T (d.ext0 T w₀) f)) 0 ∂μ
variable {T} {ψ : AddChar (AF D.host.F) ℂ}
theorem integrandS_eq (f : WO S T → ℂ) (x a : Mx D T.rank ρ) (w₀ : WO S₀ T) :
    heisO ψ S T (d.extY T a) (heisO ψ S T (d.extX T x) (heisO ψ S T (d.ext0 T w₀) f)) 0 =
      ψ (symplOH S T (d.extY T a) (d.extX T x)) * f (d.extY T a + d.extX T x + d.ext0 T w₀) := by
  simp only [heisO, zero_add, symplOH_zero_left, GlobalTheory.OrientedHeis.symplOH_add_left, wittDecomp_sympl_extDual_extAnisotropic,
    wittDecomp_sympl_extIsotropic_extAnisotropic, add_zero, AddChar.map_zero_eq_one, one_mul]
end Source
section Target
variable {T T₀ : HSp D} {ρ : ℕ} (d : HypDec T T₀ ρ) (S : HSp D)
def incX : Mx D ρ S.rank →+ WO S T where
  toFun ξ := d.jX ⬝ ξ
  map_zero' := Matrix.mul_zero _
  map_add' _ _ := Matrix.mul_add _ _ _
def incY : Mx D ρ S.rank →+ WO S T where
  toFun η := d.jY ⬝ η
  map_zero' := Matrix.mul_zero _
  map_add' _ _ := Matrix.mul_add _ _ _
def inc0 : WO S T₀ →+ WO S T where
  toFun w := d.j0 ⬝ w
  map_zero' := Matrix.mul_zero _
  map_add' _ _ := Matrix.mul_add _ _ _
def incAdj : Mx D S.rank ρ →+ WO S T where
  toFun y := d.incY S (incA D (-D.host.xi0⁻¹) • (adj y ⬝ gA S))
  map_zero' := by rw [adj_zero, Matrix.zero_mul, smul_zero, map_zero]
  map_add' _ _ := by rw [adj_add, Matrix.add_mul, smul_add, map_add]
theorem incX_apply (ξ : Mx D ρ S.rank) : d.incX S ξ = d.jX ⬝ ξ := rfl
theorem incY_apply (η : Mx D ρ S.rank) : d.incY S η = d.jY ⬝ η := rfl
theorem wittDecomp_inclAnisotropicHom_apply (w : WO S T₀) : d.inc0 S w = d.j0 ⬝ w := rfl
def coordT : WO S T ≃+ Mx D ρ S.rank × WO S T₀ × Mx D ρ S.rank where
  toFun w := (d.pX ⬝ w, d.p0 ⬝ w, d.pY ⬝ w)
  invFun p := d.incX S p.1 + d.inc0 S p.2.1 + d.incY S p.2.2
  left_inv w := by
    simp only [incX_apply, incY_apply, wittDecomp_inclAnisotropicHom_apply, ← Matrix.mul_assoc]
    rw [← Matrix.add_mul, ← Matrix.add_mul, sum_eq_one, Matrix.one_mul]
  right_inv p := by
    simp only [incX_apply, incY_apply, wittDecomp_inclAnisotropicHom_apply, Matrix.mul_add, ← Matrix.mul_assoc, pX_jX, pX_j0, pX_jY, pY_jX, pY_j0,
      pY_jY, p0_jX, p0_j0, p0_jY, Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add]
  map_add' x y := Prod.ext (Matrix.mul_add _ _ _) (Prod.ext (Matrix.mul_add _ _ _) (Matrix.mul_add _ _ _))
def qT (c : skewA D ρ) (y : Mx D S.rank ρ) : AF D.host.F :=
  symplOH S T (d.incAdj S y) (mt T (d.nC c)⁻¹ ⬝ d.incAdj S y - d.incAdj S y)
def mixT (ψ : AddChar (AF D.host.F) ℂ) (μ : Measure (Mx D ρ S.rank)) (𝓕 : Set (Mx D ρ S.rank)) (f : WO S T → ℂ)
    (y : Mx D S.rank ρ) : WO S T₀ → ℂ := fun w₀ =>
  ∫ ξ in 𝓕, heisO ψ S T (d.incX S ξ) (heisO ψ S T (d.incAdj S y) (heisO ψ S T (d.inc0 S w₀) f)) 0 ∂μ
variable {S} {ψ : AddChar (AF D.host.F) ℂ}
end Target
end HypDec
section Examples
abbrev diagSp (D : D7) (N : ℕ) (neg : Fin N → Bool) (p q : ℕ) : HSp D :=
  Examples₂.stdSpace Examples₂.star_isIntegral N neg p q
theorem diagSp_gram (N : ℕ) (neg : Fin N → Bool) (p q : ℕ) :
    (diagSp D N neg p q).gram = (Matrix.diagonal fun i => Examples₂.sgn (neg i) : Matrix (Fin N) (Fin N) D.host.E) := by
  funext i j
  exact Examples₂.stdSpace_gram_apply _ N neg p q i j
theorem gram_check {N k l : ℕ} {neg : Fin N → Bool} {p q : ℕ} (a : Matrix (Fin N) (Fin k) D.host.E)
    (b : Matrix (Fin N) (Fin l) D.host.E) (c : Matrix (Fin k) (Fin l) D.host.E)
    (h : aᴴ * (Matrix.diagonal fun i => Examples₂.sgn (neg i) : Matrix (Fin N) (Fin N) D.host.E) * b = c) :
    aᴴ ⬝ (show Matrix (Fin N) (Fin N) D.host.E from (diagSp D N neg p q).gram) ⬝ b = c := by
  rw [← h]; congr 2; exact diagSp_gram N neg p q
section Field
variable (E : Type) [Field E] [CharZero E] [StarRing E]
abbrev sgnM {N : ℕ} (neg : Fin N → Bool) : Matrix (Fin N) (Fin N) E := Matrix.diagonal fun i => Examples₂.sgn (neg i)
omit [CharZero E] in
theorem col_gram {N : ℕ} (neg : Fin N → Bool) (a b : Matrix (Fin N) (Fin 1) E) (c : Matrix (Fin 1) (Fin 1) E)
    (h : ∑ k, star (a k 0) * Examples₂.sgn (neg k) * b k 0 = c 0 0) : aᴴ * sgnM E neg * b = c := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ← h, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
omit [CharZero E] in
theorem plane_gram (a b : Matrix (Fin 2) (Fin 1) E) (ha : a = !![1; 0]) (hb : b = !![0; 1]) :
    aᴴ * sgnM E ![false, true] * a = sgnM E ![false] ∧ bᴴ * sgnM E ![false, true] * b = sgnM E ![true] ∧
    bᴴ * sgnM E ![false, true] * a = 0 := by
  subst ha hb
  refine ⟨col_gram E _ _ _ _ ?_, col_gram E _ _ _ _ ?_, col_gram E _ _ _ _ ?_⟩ <;> simp [Fin.sum_univ_two, Examples₂.sgn]
theorem three_gram (e e' i : Matrix (Fin 3) (Fin 1) E) (he : e = !![0; 1; 1]) (he' : e' = !![0; 1 / 2; -(1 / 2)])
    (hi : i = !![1; 0; 0]) :
    eᴴ * sgnM E ![false, false, true] * e = 0 ∧ e'ᴴ * sgnM E ![false, false, true] * e' = 0 ∧
    e'ᴴ * sgnM E ![false, false, true] * e = 1 ∧ iᴴ * sgnM E ![false, false, true] * i = sgnM E ![false] ∧
    iᴴ * sgnM E ![false, false, true] * e = 0 ∧ iᴴ * sgnM E ![false, false, true] * e' = 0 := by
  subst he he' hi
  refine ⟨col_gram E _ _ _ _ ?_, col_gram E _ _ _ _ ?_, col_gram E _ _ _ _ ?_, col_gram E _ _ _ _ ?_,
    col_gram E _ _ _ _ ?_, col_gram E _ _ _ _ ?_⟩ <;> simp [Fin.sum_univ_three, Examples₂.sgn]
  norm_num
end Field
def orthDecPlane (D : D7) :
    OrthDec (diagSp D 2 ![false, true] 1 1) (diagSp D 1 ![false] 1 0) (diagSp D 1 ![true] 0 1) where
  iA := (!![1; 0] : Matrix (Fin 2) (Fin 1) D.host.E)
  iB := (!![0; 1] : Matrix (Fin 2) (Fin 1) D.host.E)
  isoA := (gram_check _ _ _ (plane_gram D.host.E _ _ rfl rfl).1).trans (diagSp_gram 1 _ 1 0).symm
  isoB := (gram_check _ _ _ (plane_gram D.host.E _ _ rfl rfl).2.1).trans (diagSp_gram 1 _ 0 1).symm
  orth := gram_check _ _ _ (plane_gram D.host.E _ _ rfl rfl).2.2
  rank_add := rfl
def hypDecThree (D : D7) : HypDec (diagSp D 3 ![false, false, true] 2 1) (diagSp D 1 ![false] 1 0) 1 where
  e := (!![0; 1; 1] : Matrix (Fin 3) (Fin 1) D.host.E)
  e' := (!![0; 1 / 2; -(1 / 2)] : Matrix (Fin 3) (Fin 1) D.host.E)
  i₀ := (!![1; 0; 0] : Matrix (Fin 3) (Fin 1) D.host.E)
  ee := gram_check _ _ _ (three_gram D.host.E _ _ _ rfl rfl rfl).1
  e'e' := gram_check _ _ _ (three_gram D.host.E _ _ _ rfl rfl rfl).2.1
  e'e := gram_check _ _ _ (three_gram D.host.E _ _ _ rfl rfl rfl).2.2.1
  iso := (gram_check _ _ _ (three_gram D.host.E _ _ _ rfl rfl rfl).2.2.2.1).trans (diagSp_gram 1 _ 1 0).symm
  i₀e := gram_check _ _ _ (three_gram D.host.E _ _ _ rfl rfl rfl).2.2.2.2.1
  i₀e' := gram_check _ _ _ (three_gram D.host.E _ _ _ rfl rfl rfl).2.2.2.2.2
  rank_add := rfl
example {S S₀ T : HSp D} (d : HypDec S S₀ 0) (ψ : AddChar (AF D.host.F) ℂ) (f : WO S T → ℂ) (x a : Mx D T.rank 0)
    (w₀ : WO S₀ T) :
    heisO ψ S T (d.extY T a) (heisO ψ S T (d.extX T x) (heisO ψ S T (d.ext0 T w₀) f)) 0 = f (d.ext0 T w₀) := by
  rw [d.integrandS_eq, Subsingleton.elim a 0, Subsingleton.elim x 0, map_zero, map_zero, symplOH_zero_left,
    AddChar.map_zero_eq_one, one_mul, zero_add, zero_add]
end Examples
end GlobalTheory.MixModel
end


