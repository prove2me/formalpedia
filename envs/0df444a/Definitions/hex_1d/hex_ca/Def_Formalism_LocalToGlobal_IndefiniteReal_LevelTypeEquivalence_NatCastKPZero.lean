-- Prove2me | Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:16:54.706785+00:00
-- url     : https://prove2.me/theorems/1dca69f1-5595-51e8-bbba-5d9b8acffdbc
-- title:
--   Nat Cast KPZero
-- statement:
--   Definitions and structural lemmas for Nat Cast KPZero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/NatCastKPZero.lean

import Definitions.hex_86.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelA
import Definitions.hex_ae.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelASt
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Matrix
open scoped TensorProduct Matrix
namespace Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
theorem lamAf_eq_hatL (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) :
    (lamAf (F := D.host.F) Λ : Set (Fin V.rank → D.host.E ⊗[D.host.F] Formalism.MainNotions.S.Af D.host.F)) =
      (Formalism.L2.Herm.hatL (F := D.host.F) Λ : Set (Fin V.rank → D.host.E ⊗[D.host.F] Formalism.L2.Herm.Af D.host.F)) := by
  unfold lamAf Formalism.L2.Herm.hatL Formalism.UG.latS
  rw [Set.image_eq_range]
  rfl
theorem dual_of_dualL {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)}
    (h : Formalism.L2.Herm.dualL D.sp.cm V Λ = Λ) (x : Fin V.rank → D.host.E) : x ∈ Λ ↔
      ∀ y ∈ Λ, Formalism.UG.hform (starRingEnd D.host.E) V.gram y x ∈ (algebraMap (𝓞 D.host.E) D.host.E).range := by
  have hsub : ∀ z ∈ Submodule.span (𝓞 D.host.E)
      (Formalism.BasicNotions.dualSet (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram Λ),
      z ∈ Formalism.BasicNotions.dualSet (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram Λ := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => exact hz
    | zero =>
      intro y _
      refine ⟨0, ?_⟩
      simp [Formalism.UG.hform]
    | add a b _ _ ha hb =>
      intro y hy
      obtain ⟨u, hu⟩ := ha y hy
      obtain ⟨w, hw⟩ := hb y hy
      refine ⟨u + w, ?_⟩
      simp only [Formalism.UG.hform, Pi.add_apply, mul_add, Finset.sum_add_distrib] at hu hw ⊢
      rw [map_add, hu, hw]
    | smul c a _ ha =>
      intro y hy
      obtain ⟨u, hu⟩ := ha y hy
      refine ⟨c * u, ?_⟩
      have e : Formalism.UG.hform (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram y (c • a) =
          algebraMap (𝓞 D.host.E) D.host.E c * Formalism.UG.hform (D.sp.cm.sig : D.host.E →+* D.host.E) V.gram y a := by
        simp only [Formalism.UG.hform, Pi.smul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def]
        ring
      rw [e, map_mul, hu]
  constructor
  · intro hx y hy
    rw [← h] at hx
    exact hsub x hx y hy
  · intro hx
    rw [← h]
    exact Submodule.subset_span hx
def framesB {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}
    (hB : Lev.IsBaseFrame V β Λ N) : UI.Frames D V :=
  UI.framesL D V Λ
    (by
      obtain ⟨-, -, hN, -, hΛ⟩ := hB
      let φ : (Fin V.rank → D.host.E) →ₗ[𝓞 D.host.E] (Fin V.rank → D.host.E) := (N : 𝓞 D.host.E) • LinearMap.id
      have hinj : Function.Injective φ := by
        intro x y hxy
        have hN' : ((N : 𝓞 D.host.E) : D.host.E) ≠ 0 := by simpa using hN.ne'
        funext i
        have := congrFun hxy i
        simp only [φ, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply] at this
        rw [Algebra.smul_def, Algebra.smul_def] at this
        exact mul_left_cancel₀ hN' this
      apply Submodule.fg_of_fg_map_injective φ hinj
      have hle : Λ.map φ ≤ UI.Lv D V := by
        rintro _ ⟨x, hx, rfl⟩
        have := hΛ x hx
        simp only [φ, LinearMap.smul_apply, LinearMap.id_apply]
        rw [show ((N : 𝓞 D.host.E) • x) = (N : D.host.E) • x by
          funext i; simp [Algebra.smul_def]]
        exact (UI.mem_Lv D V _).mpr this
      haveI : IsNoetherian (𝓞 D.host.E) (UI.Lv D V) := isNoetherian_of_fg_of_noetherian _ (UI.L_fg D V)
      have hfg := IsNoetherian.noetherian ((Λ.map φ).comap (UI.Lv D V).subtype)
      have e : ((Λ.map φ).comap (UI.Lv D V).subtype).map (UI.Lv D V).subtype = Λ.map φ := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype]
        exact inf_eq_right.mpr hle
      rw [← e]
      exact hfg.map _)
    (by
      obtain ⟨-, -, hN, h0, -⟩ := hB
      rw [eq_top_iff, ← UI.L_span D V]
      apply Submodule.span_le.mpr
      intro x hx
      have hxN := h0 x ((UI.mem_Lv D V x).mp hx)
      have hN' : (N : D.host.E) ≠ 0 := by exact_mod_cast hN.ne'
      have : x = (N : D.host.E)⁻¹ • ((N : D.host.E) • x) := by rw [smul_smul, inv_mul_cancel₀ hN', one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hxN))
    (dual_of_dualL hB.2.1)
section Core
variable {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)}
theorem frame_mem (hF : Formalism.L2.DIV.IsFrame β Λ) (v : Fin V.rank → Lev.EAf D) :
    v ∈ (lamAf (F := D.host.F) Λ : Set (Fin V.rank → Lev.EAf D)) ↔
      ∀ i, ((β⁻¹).val *ᵥ v) i ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by
  rw [lamAf_eq_hatL]
  exact hF v
theorem col_mem (hF : Formalism.L2.DIV.IsFrame β Λ) (j : Fin V.rank) :
    (fun i => β.val i j) ∈ (lamAf (F := D.host.F) Λ : Set (Fin V.rank → Lev.EAf D)) := by
  rw [frame_mem hF]
  intro i
  have e : ((β⁻¹).val *ᵥ (fun i => β.val i j)) i = ((β⁻¹).val * β.val) i j := rfl
  rw [e, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_apply]
  split_ifs
  · exact Subring.one_mem _
  · exact Subring.zero_mem _
theorem conj_int (hF : Formalism.L2.DIV.IsFrame β Λ) (x : GL (Fin V.rank) (Lev.EAf D))
    (hx : ∀ v, v ∈ (lamAf (F := D.host.F) Λ : Set (Fin V.rank → Lev.EAf D)) →
      x.val *ᵥ v ∈ (lamAf (F := D.host.F) Λ : Set (Fin V.rank → Lev.EAf D))) (i j : Fin V.rank) :
    ((β⁻¹).val * x.val * β.val) i j ∈ Formalism.L2.Herm.intAf D.host.F D.host.E := by
  have h := (frame_mem hF _).mp (hx _ (col_mem hF j)) i
  have e : ((β⁻¹).val * x.val * β.val) i j = ((β⁻¹).val *ᵥ (x.val *ᵥ (fun i => β.val i j))) i := by
    rw [Matrix.mulVec_mulVec]; rfl
  rw [e]
  exact h
end Core
section Main
variable {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}
def Stabs (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (g : GL (Fin V.rank) (Lev.EAf D)) : Prop :=
  ∀ v, v ∈ (lamAf (F := D.host.F) Λ : Set (Fin V.rank → Lev.EAf D)) →
    g.val *ᵥ v ∈ (lamAf (F := D.host.F) Λ : Set (Fin V.rank → Lev.EAf D))
theorem conj_mul (β g : GL (Fin V.rank) (Lev.EAf D)) :
    ((β⁻¹).val * g.val * β.val) * ((β⁻¹).val * (g⁻¹).val * β.val) = 1 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc β.val (β⁻¹).val, Units.mul_inv, Matrix.one_mul, ← Matrix.mul_assoc g.val (g⁻¹).val,
    Units.mul_inv, Matrix.one_mul, Units.inv_mul]
def yMat (hF : Formalism.L2.DIV.IsFrame β Λ) (g : GL (Fin V.rank) (Lev.EAf D)) (hg : Stabs Λ g) :
    Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.Herm.intAf D.host.F D.host.E) :=
  Matrix.of fun i j => ⟨((β⁻¹).val * g.val * β.val) i j, conj_int hF g hg i j⟩
theorem yMat_map (hF : Formalism.L2.DIV.IsFrame β Λ) (g : GL (Fin V.rank) (Lev.EAf D)) (hg : Stabs Λ g) :
    (yMat hF g hg).map (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype = (β⁻¹).val * g.val * β.val := by
  ext i j; rfl
theorem yMat_mul (hF : Formalism.L2.DIV.IsFrame β Λ) (g : GL (Fin V.rank) (Lev.EAf D)) (hg : Stabs Λ g)
    (hgi : Stabs Λ g⁻¹) : yMat hF g hg * yMat hF g⁻¹ hgi = 1 := by
  have hinj : Function.Injective fun M : Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.Herm.intAf D.host.F D.host.E) =>
      M.map (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype := Matrix.map_injective Subtype.val_injective
  apply hinj
  have e : (yMat hF g hg * yMat hF g⁻¹ hgi).map (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype =
      (1 : Matrix (Fin V.rank) (Fin V.rank) (Formalism.L2.Herm.intAf D.host.F D.host.E)).map
        (Formalism.L2.Herm.intAf D.host.F D.host.E).subtype := by
    rw [Matrix.map_mul, yMat_map, yMat_map, conj_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  exact e
theorem yMat_congr (hF : Formalism.L2.DIV.IsFrame β Λ) {g g' : GL (Fin V.rank) (Lev.EAf D)} (h : g = g') (hg : Stabs Λ g)
    (hg' : Stabs Λ g') : yMat hF g hg = yMat hF g' hg' := by
  subst h; rfl
def yOf (hF : Formalism.L2.DIV.IsFrame β Λ) (g : GL (Fin V.rank) (Lev.EAf D)) (hg : Stabs Λ g) (hgi : Stabs Λ g⁻¹) :
    GL (Fin V.rank) (Formalism.L2.Herm.intAf D.host.F D.host.E) :=
  ⟨yMat hF g hg, yMat hF g⁻¹ hgi, yMat_mul hF g hg hgi,
    by
      have hgi' : Stabs Λ g⁻¹⁻¹ := by rw [inv_inv]; exact hg
      have h := yMat_mul hF g⁻¹ hgi hgi'
      have e : yMat hF g⁻¹⁻¹ hgi' = yMat hF g hg := yMat_congr hF (inv_inv g) hgi' hg
      rw [e] at h
      exact h⟩
end Main
end Formalism.IndefR.Eqv
end


