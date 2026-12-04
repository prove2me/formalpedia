-- Prove2me | Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:52:30.385983+00:00
-- url     : https://prove2.me/theorems/85cf34ae-aea2-5980-8e8c-59fe789dabc5
-- title:
--   Lat Dict
-- statement:
--   Definitions and structural lemmas for Lat Dict, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/LatDict.lean

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_8c.hex_9a.Thm_Formalism_L2_SG_Pf_crd_add
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_f1.hex_44.Thm_Formalism_UG_P_rational_points_le_holds
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_83.hex_2a.Thm_PIW_AdelClassFin_dictTop_sig
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_c0.hex_14.Thm_PI_TCS_Tr_eq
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level
set_option linter.dupNamespace false
namespace Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace LatDict
section Basic
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
abbrev Tm (h : Hfin X u) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) :=
  X.B.I.fmat (((h : X.B.I.Gf) * X.xu u)⁻¹)
end Basic
section VProj
variable {D : D7} (X : HidaSetting D)
theorem hT_herm (x y : (VS D).V) : (VS D).hT y x = star ((VS D).hT x y) := by
  have h := (VS D).herm.eq x y
  rw [← h]
  rfl
theorem hT_f_prV (a : Fin D.R.rS) (v : (VS D).V) : (VS D).hT (X.fY a) (prV X v) = 0 := by
  simp [prV_apply, map_sub, map_sum, hT_f_e, X.ff]
theorem hT_e_prV (a : Fin D.R.rS) (v : (VS D).V) : (VS D).hT (X.eX a) (prV X v) = 0 := by
  simp [prV_apply, map_sub, map_sum, X.ee, X.ef]
def Xs : Submodule D.host.E (VS D).V := Submodule.span D.host.E (Set.range X.eX)
theorem eX_mem_Xs (a : Fin D.R.rS) : X.eX a ∈ Xs X := Submodule.subset_span ⟨a, rfl⟩
theorem hT_left_span {S : Set (VS D).V} {w : (VS D).V} (hS : ∀ s ∈ S, (VS D).hT s w = 0) {x : (VS D).V}
    (hx : x ∈ Submodule.span D.host.E S) : (VS D).hT x w = 0 := by
  induction hx using Submodule.span_induction with
  | mem s hs => exact hS s hs
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
  | smul c a _ ha => rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, ha, smul_zero]
theorem hT_right_span {S : Set (VS D).V} {w : (VS D).V} (hS : ∀ s ∈ S, (VS D).hT w s = 0) {x : (VS D).V}
    (hx : x ∈ Submodule.span D.host.E S) : (VS D).hT w x = 0 := by
  induction hx using Submodule.span_induction with
  | mem s hs => exact hS s hs
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]
theorem hT_Xs_prV {x : (VS D).V} (hx : x ∈ Xs X) (w : (VS D).V) : (VS D).hT x (prV X w) = 0 :=
  hT_left_span (by rintro _ ⟨a, rfl⟩; exact hT_e_prV X a w) hx
theorem hT_Xs_Xs {x y : (VS D).V} (hx : x ∈ Xs X) (hy : y ∈ Xs X) : (VS D).hT x y = 0 := by
  refine hT_left_span (fun s hs => ?_) hx
  obtain ⟨a, rfl⟩ := hs
  exact hT_right_span (by rintro _ ⟨b, rfl⟩; exact X.ee a b) hy
theorem sub_prV_eq (v : (VS D).V) :
    v - prV X v = ∑ a, (VS D).hT (X.fY a) v • X.eX a + ∑ a, (VS D).hT (X.eX a) v • X.fY a := by
  rw [prV_apply]; abel
end VProj
section GW
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def gW (γ : (VS D).V ≃ₗ[D.host.E] (VS D).V) : (VS D).V →ₗ[D.host.E] (VS D).V :=
  (LinearMap.id - prV X) + prV X ∘ₗ (γ : (VS D).V →ₗ[D.host.E] (VS D).V) ∘ₗ prV X
end GW
section Rat
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def ratMat (g : (VS D).V →ₗ[D.host.E] (VS D).V) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E :=
  (X.ιE.symm : D.host.E →+* X.B.I.E).mapMatrix (LinearMap.toMatrix X.bas X.bas g)
theorem ratMat_comp (f g : (VS D).V →ₗ[D.host.E] (VS D).V) : ratMat X (f ∘ₗ g) = ratMat X f * ratMat X g := by
  rw [ratMat, LinearMap.toMatrix_comp X.bas X.bas X.bas, map_mul]
  rfl
theorem ratMat_id : ratMat X LinearMap.id = 1 := by
  rw [ratMat, LinearMap.toMatrix_id, map_one]
def ratGL (g g' : (VS D).V →ₗ[D.host.E] (VS D).V) (h1 : g ∘ₗ g' = LinearMap.id) (h2 : g' ∘ₗ g = LinearMap.id) :
    GL (Fin X.B.I.n) X.B.I.E :=
  ⟨ratMat X g, ratMat X g', by rw [← ratMat_comp, h1, ratMat_id], by rw [← ratMat_comp, h2, ratMat_id]⟩
theorem conjT_map (v : InfinitePlace X.B.I.F) (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) :
    (M.map (X.B.I.φ v))ᴴ = (Formalism.UG.cT (starRingEnd X.B.I.E) M).map (X.B.I.φ v) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Formalism.UG.cT, Matrix.transpose_apply, starRingEnd_apply]
  rw [X.B.I.cm.cmUnram.2.1 (X.B.I.φ v) (M j i)]
  rfl
def rinfU (M : GL (Fin X.B.I.n) X.B.I.E) (v : InfinitePlace X.B.I.F) : (Matrix (Fin X.B.I.n) (Fin X.B.I.n) ℂ)ˣ :=
  ⟨(X.B.I.P v)⁻¹ * (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * X.B.I.P v,
    (X.B.I.P v)⁻¹ * ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * X.B.I.P v,
    by
      have e1 : (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) = 1 := by
        rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
      calc (X.B.I.P v)⁻¹ * (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * X.B.I.P v *
            ((X.B.I.P v)⁻¹ * ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * X.B.I.P v)
          = (X.B.I.P v)⁻¹ * (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * (X.B.I.P v * (X.B.I.P v)⁻¹) *
            ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * X.B.I.P v := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Formalism.MainNotions.LeviCoordinates.rrg_P_mul_inv, Matrix.mul_one, Matrix.mul_assoc ((X.B.I.P v)⁻¹), e1,
              Matrix.mul_one, Formalism.MainNotions.LeviCoordinates.rrg_P_inv_mul],
    by
      have e1 : ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) = 1 := by
        rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]
      calc (X.B.I.P v)⁻¹ * ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * X.B.I.P v *
            ((X.B.I.P v)⁻¹ * (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * X.B.I.P v)
          = (X.B.I.P v)⁻¹ * ((M⁻¹ : GL (Fin X.B.I.n) X.B.I.E) : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) *
            (X.B.I.P v * (X.B.I.P v)⁻¹) * (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * X.B.I.P v := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Formalism.MainNotions.LeviCoordinates.rrg_P_mul_inv, Matrix.mul_one, Matrix.mul_assoc ((X.B.I.P v)⁻¹), e1,
              Matrix.mul_one, Formalism.MainNotions.LeviCoordinates.rrg_P_inv_mul]⟩
theorem conj_inUJ {m : Type} [Fintype m] [DecidableEq m] (Q A J0 Jm : Matrix m m ℂ) (hQ : Q * Q⁻¹ = 1)
    (hJ : Qᴴ * J0 * Q = Jm) (hA : Aᴴ * J0 * A = J0) : (Q⁻¹ * A * Q)ᴴ * Jm * (Q⁻¹ * A * Q) = Jm := by
  have hQH : (Q⁻¹)ᴴ * Qᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hQ, Matrix.conjTranspose_one]
  rw [← hJ]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((Q⁻¹)ᴴ) (Qᴴ), hQH, Matrix.one_mul, ← Matrix.mul_assoc Q (Q⁻¹), hQ, Matrix.one_mul,
    ← Matrix.mul_assoc J0 A Q, ← Matrix.mul_assoc Aᴴ (J0 * A) Q, ← Matrix.mul_assoc Aᴴ J0 A, hA]
theorem rinfU_mem (M : GL (Fin X.B.I.n) X.B.I.E) (hM : M ∈ Formalism.UG.UJ (starRingEnd X.B.I.E) X.B.I.J)
    (v : InfinitePlace X.B.I.F) : rinfU X M v ∈ Formalism.REAL.UJ (X.B.I.ε v) := by
  have hM' : Formalism.UG.cT (starRingEnd X.B.I.E) (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) * X.B.I.J *
      (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) = X.B.I.J := hM
  have hA : ((M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v))ᴴ * X.B.I.J.map (X.B.I.φ v) *
      (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) = X.B.I.J.map (X.B.I.φ v) := by
    rw [conjT_map, ← Matrix.map_mul, ← Matrix.map_mul, hM']
  exact conj_inUJ _ _ _ _ (Formalism.MainNotions.LeviCoordinates.rrg_P_mul_inv X.B.I v) (X.B.I.P_spec v) hA
def rfinU (M : GL (Fin X.B.I.n) X.B.I.E) (hM : M ∈ Formalism.UG.UJ (starRingEnd X.B.I.E) X.B.I.J) : X.B.I.Gf :=
  ⟨Formalism.UG.bc (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) M,
    Formalism.UG.P.rational_points_le_holds X.B.I.F X.B.I.E (Fin X.B.I.n) X.B.I.cm.sig X.B.I.J (Af X.B.I.F)
      ⟨M, by rw [PIW.AdelClassFin.dictTop_sig]; exact hM, rfl⟩⟩
def ratGam (M : GL (Fin X.B.I.n) X.B.I.E) (hM : M ∈ Formalism.UG.UJ (starRingEnd X.B.I.E) X.B.I.J)
    (hfix : ∀ y ∈ fixSet X u, (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ y = y) : Gam X u :=
  ⟨((fun v => ⟨rinfU X M v, rinfU_mem X M hM v⟩), rfinU X M hM), by
    refine Subgroup.mem_inf.2 ⟨⟨M, hM, fun v => rfl, rfl⟩, Subgroup.mem_prod.2 ⟨?_, ?_⟩⟩
    · intro v y hy
      show ((X.B.I.P v)⁻¹ * (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) * X.B.I.P v) *ᵥ rv X.B.I v y = rv X.B.I v y
      have hφ : (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (X.B.I.φ v) *ᵥ (fun i => X.B.I.φ v (y i)) = fun i => X.B.I.φ v (y i) := by
        funext i
        have h5 := RingHom.map_mulVec (X.B.I.φ v) (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) y i
        rw [hfix y hy] at h5
        exact h5.symm
      simp only [rv]
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec _ (X.B.I.P v) ((X.B.I.P v)⁻¹),
        Formalism.MainNotions.LeviCoordinates.rrg_P_mul_inv, one_mulVec, hφ]
    · intro y hy
      show (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E).map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) *ᵥ incl X.B.I y = incl X.B.I y
      funext i
      have h5 := RingHom.map_mulVec (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F))
        (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) y i
      rw [hfix y hy] at h5
      exact h5.symm⟩
end Rat
section Inj
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Inj
section Row
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
end Row
section Row2
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
open Formalism.MainNotions.S.Lat
end Row2
section Genus
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
abbrev ιO : 𝓞 X.B.I.E ≃+* 𝓞 D.host.E := NumberField.RingOfIntegers.mapRingEquiv X.ιE
end Genus
section Hyp
variable {D : D7} (e g : Fin D.R.rS → (VS D).V)
def prH (v : (VS D).V) : (VS D).V :=
  v - ∑ a, (VS D).hT (g a) v • e a - ∑ a, (VS D).hT (e a) v • g a
variable {e g}
section
variable (hee : ∀ a b, (VS D).hT (e a) (e b) = 0) (hgg : ∀ a b, (VS D).hT (g a) (g b) = 0)
  (heg : ∀ a b, (VS D).hT (e a) (g b) = if a = b then 1 else 0)
include hee hgg heg
theorem hT_g_e (a b : Fin D.R.rS) : (VS D).hT (g a) (e b) = if b = a then 1 else 0 := by
  rw [hT_herm, heg]; split_ifs <;> simp
theorem hT_g_prH (a : Fin D.R.rS) (v : (VS D).V) : (VS D).hT (g a) (prH e g v) = 0 := by
  simp [prH, map_sub, map_sum, hT_g_e hee hgg heg, hgg]
theorem hT_e_prH (a : Fin D.R.rS) (v : (VS D).V) : (VS D).hT (e a) (prH e g v) = 0 := by
  simp [prH, map_sub, map_sum, hee, heg]
theorem hT_hyp (α β α' β' : Fin D.R.rS → D.host.E) (p p' : (VS D).V)
    (hp : ∀ a, (VS D).hT (e a) p = 0 ∧ (VS D).hT (g a) p = 0)
    (hp' : ∀ a, (VS D).hT (e a) p' = 0 ∧ (VS D).hT (g a) p' = 0) :
    (VS D).hT (∑ a, α a • e a + ∑ a, β a • g a + p) (∑ a, α' a • e a + ∑ a, β' a • g a + p') =
      ∑ a, (star (α a) * β' a + star (β a) * α' a) + (VS D).hT p p' := by
  have hpe : ∀ a, (VS D).hT p (e a) = 0 := fun a => by rw [hT_herm, (hp a).1, star_zero]
  have hpg : ∀ a, (VS D).hT p (g a) = 0 := fun a => by rw [hT_herm, (hp a).2, star_zero]
  simp only [map_add, map_sum, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.map_smulₛₗ,
    LinearMap.smul_apply, smul_eq_mul, hee, heg, hgg, hT_g_e hee hgg heg, (hp' _).1, (hp' _).2, hpe, hpg,
    mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_ite, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, starRingEnd_apply]
  rw [Finset.sum_add_distrib]
  simp only [RingHom.id_apply]
  rw [add_comm (∑ x, α' x * star (β x))]
  congr 1
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
end
end Hyp
section Delta
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def prHL (e g : Fin D.R.rS → (VS D).V) : (VS D).V →ₗ[D.host.E] (VS D).V :=
  LinearMap.id - ∑ a, ((VS D).hT (g a)).smulRight (e a) - ∑ a, ((VS D).hT (e a)).smulRight (g a)
theorem prHL_apply (e g : Fin D.R.rS → (VS D).V) (v : (VS D).V) : prHL e g v = prH e g v := by
  simp [prHL, prH, LinearMap.sub_apply, LinearMap.sum_apply]
def dlt (f' : Fin D.R.rS → (VS D).V) : (VS D).V →ₗ[D.host.E] (VS D).V :=
  ∑ a, ((VS D).hT (X.fY a)).smulRight (X.eX a) + ∑ a, ((VS D).hT (X.eX a)).smulRight (f' a) +
    prHL X.eX f' ∘ₗ prV X
theorem dlt_apply (f' : Fin D.R.rS → (VS D).V) (v : (VS D).V) :
    dlt X f' v = ∑ a, (VS D).hT (X.fY a) v • X.eX a + ∑ a, (VS D).hT (X.eX a) v • f' a + prH X.eX f' (prV X v) := by
  simp [dlt, LinearMap.add_apply, LinearMap.sum_apply, prHL_apply]
variable {f' : Fin D.R.rS → (VS D).V} (hff : ∀ a b, (VS D).hT (f' a) (f' b) = 0)
  (hef : ∀ a b, (VS D).hT (X.eX a) (f' b) = if a = b then 1 else 0)
include hff hef in
theorem dlt_isom (v v' : (VS D).V) : (VS D).hT (dlt X f' v) (dlt X f' v') = (VS D).hT v v' := by
  have hee := X.ee
  have hpv : ∀ w : (VS D).V, ∀ a, (VS D).hT (X.eX a) (prH X.eX f' (prV X w)) = 0 ∧
      (VS D).hT (f' a) (prH X.eX f' (prV X w)) = 0 :=
    fun w a => ⟨hT_e_prH hee hff hef a _, hT_g_prH hee hff hef a _⟩
  have hpw : ∀ w : (VS D).V, ∀ a, (VS D).hT (X.eX a) (prV X w) = 0 ∧ (VS D).hT (X.fY a) (prV X w) = 0 :=
    fun w a => ⟨hT_e_prV X a w, hT_f_prV X a w⟩

  have hxi : ∀ w : (VS D).V, prH X.eX f' (prV X w) =
      prV X w - ∑ a, (VS D).hT (f' a) (prV X w) • X.eX a := by
    intro w
    simp [prH, hT_e_prV]
  have hXi : ∀ w : (VS D).V, ∑ a, (VS D).hT (f' a) (prV X w) • X.eX a ∈ Xs X :=
    fun w => Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (eX_mem_Xs X a)
  have hW : (VS D).hT (prH X.eX f' (prV X v)) (prH X.eX f' (prV X v')) = (VS D).hT (prV X v) (prV X v') := by
    rw [hxi, hxi]
    have h1 := hT_Xs_Xs X (hXi v) (hXi v')
    have h2 : (VS D).hT (∑ a, (VS D).hT (f' a) (prV X v) • X.eX a) (prV X v') = 0 := hT_Xs_prV X (hXi v) v'
    have h3 : (VS D).hT (prV X v) (∑ a, (VS D).hT (f' a) (prV X v') • X.eX a) = 0 := by
      rw [hT_herm, hT_Xs_prV X (hXi v') v, star_zero]
    simp only [map_sub, LinearMap.sub_apply, h1, h2, h3, sub_zero]
  have hd1 := hT_hyp hee hff hef (fun a => (VS D).hT (X.fY a) v) (fun a => (VS D).hT (X.eX a) v)
    (fun a => (VS D).hT (X.fY a) v') (fun a => (VS D).hT (X.eX a) v') _ _ (hpv v) (hpv v')
  have hd2 := hT_hyp hee X.ff X.ef (fun a => (VS D).hT (X.fY a) v) (fun a => (VS D).hT (X.eX a) v)
    (fun a => (VS D).hT (X.fY a) v') (fun a => (VS D).hT (X.eX a) v') _ _ (hpw v) (hpw v')
  have ev : ∀ w : (VS D).V, w = ∑ a, (VS D).hT (X.fY a) w • X.eX a + ∑ a, (VS D).hT (X.eX a) w • X.fY a + prV X w :=
    fun w => by rw [← sub_prV_eq]; abel
  beta_reduce at hd1 hd2
  rw [dlt_apply, dlt_apply, hd1, hW]
  conv_rhs => rw [ev v, ev v']
  rw [hd2]
end Delta
section Surj
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
open Formalism.MainNotions.S.Lat
end Surj
section Surj2
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
open Formalism.MainNotions.S.Lat
theorem dlt_inj {f' : Fin D.R.rS → (VS D).V} (hff : ∀ a b, (VS D).hT (f' a) (f' b) = 0)
    (hef : ∀ a b, (VS D).hT (X.eX a) (f' b) = if a = b then 1 else 0) : Function.Injective (dlt X f') := by
  intro v w hvw
  have h0 : ∀ y, (VS D).hT (v - w) y = 0 := by
    intro y
    have := dlt_isom X hff hef (v - w) y
    rw [map_sub, hvw, sub_self, map_zero, LinearMap.zero_apply] at this
    exact this.symm
  exact sub_eq_zero.1 ((VS D).nondeg.1 _ h0)
def dltE {f' : Fin D.R.rS → (VS D).V} (hff : ∀ a b, (VS D).hT (f' a) (f' b) = 0)
    (hef : ∀ a b, (VS D).hT (X.eX a) (f' b) = if a = b then 1 else 0) : (VS D).V ≃ₗ[D.host.E] (VS D).V :=
  LinearEquiv.ofInjectiveEndo (dlt X f') (dlt_inj X hff hef)
theorem crd_add (x y : (VS D).V) : X.crd (x + y) = X.crd x + X.crd y := by
  funext i; simp [HidaSetting.crd, crdOf]
def crdHom : (VS D).V →+ (Fin X.B.I.n → X.B.I.E) := AddMonoidHom.mk' X.crd (crd_add X)
end Surj2
end LatDict
open LatDict
end Formalism.L2.SG.Pf


