-- Prove2me | Definitions.hex_53.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConjugateAdjointDagger
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConjugateAdjointDagger
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:45:36.31226+00:00
-- url     : https://prove2.me/theorems/53d84b2f-fcb4-5b00-af16-1d9ce243fd6a
-- title:
--   Conjugate Adjoint Dagger
-- statement:
--   Definitions and structural lemmas for Conjugate Adjoint Dagger, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ConjugateAdjointDagger.lean

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_20.hex_6c.Thm_Formalism_MainNotions_StandardLattice_cj_cj
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_88.hex_0e.Thm_GlobalTheory_MixModel_actO_eq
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
import Theorems.hex_3b.hex_83.Thm_GlobalTheory_MixModel_mt_inv
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum GlobalTheory.MixModel GlobalTheory.ChiGrid
open IsDedekindDomain NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger
variable {D : D7}
abbrev Rep (S T : HSp D) : Type := GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)
abbrev Chr (D : D7) : Type := (AE D)ˣ →* Circle
def prodSpan {X X₁ X₂ : Type} (e : X → X₁ × X₂) (P₁ : (X₁ → ℂ) → Prop) (P₂ : (X₂ → ℂ) → Prop) : Submodule ℂ (X → ℂ) :=
  Submodule.span ℂ {g | ∃ f₁ f₂, P₁ f₁ ∧ P₂ f₂ ∧ g = fun w => f₁ (e w).1 * f₂ (e w).2}
def UnifLimit {X : Type} (M : Submodule ℂ (X → ℂ)) (f : X → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g ∈ M, ∀ w, ‖f w - g w‖ ≤ ε
structure TensorSource (ψ : AddChar (AF D.host.F) ℂ) {S A B : HSp D} (d : OrthDec S A B) (T : HSp D) : Prop where

  box_theta : ∀ fA fB, IsThetaFunO ψ A T fA → IsThetaFunO ψ B T fB → IsThetaFunO ψ S T (d.boxS T fA fB)

  box_zero : ∀ fA fB, d.boxS T fA fB 0 = fA 0 * fB 0

  heis_box : ∀ fA fB,
    (∀ u, heisO ψ S T ((d.resS T).symm (u, 0)) (d.boxS T fA fB) = d.boxS T (heisO ψ A T u fA) fB) ∧
    ∀ v, heisO ψ S T ((d.resS T).symm (0, v)) (d.boxS T fA fB) = d.boxS T fA (heisO ψ B T v fB)

  slice_theta : ∀ f, IsThetaFunO ψ S T f →
    (∀ v, IsThetaFunO ψ A T fun u => f ((d.resS T).symm (u, v))) ∧
    ∀ u, IsThetaFunO ψ B T fun v => f ((d.resS T).symm (u, v))

  dense : ∀ f, IsThetaFunO ψ S T f → UnifLimit (prodSpan (d.resS T) (IsThetaFunO ψ A T) (IsThetaFunO ψ B T)) f

  om_box : ∀ (χA χB χT : Chr D) (omS : Rep S T) (omA : Rep A T) (omB : Rep B T),
    IsWeilDatumO ψ S T (χA * χB) χT omS → IsWeilDatumO ψ A T χA χT omA → IsWeilDatumO ψ B T χB χT omB →
    ∀ a b h fA fB, IsThetaFunO ψ A T fA → IsThetaFunO ψ B T fB →
      omS (d.emb (a, b), h) (d.boxS T fA fB) = d.boxS T (omA (a, h) fA) (omB (b, h) fB)

  om_slice : ∀ (χA χB χT : Chr D) (omS : Rep S T) (omA : Rep A T) (omB : Rep B T),
    IsWeilDatumO ψ S T (χA * χB) χT omS → IsWeilDatumO ψ A T χA χT omA → IsWeilDatumO ψ B T χB χT omB →
    ∀ a b h f, IsThetaFunO ψ S T f → ∀ v,
      IsThetaFunO ψ A T (fun u' => omB (b, h) (fun v' => f ((d.resS T).symm (u', v'))) v) ∧
      ∀ u, omS (d.emb (a, b), h) f ((d.resS T).symm (u, v)) =
        omA (a, h) (fun u' => omB (b, h) (fun v' => f ((d.resS T).symm (u', v'))) v) u
structure TensorTarget (ψ : AddChar (AF D.host.F) ℂ) {T A B : HSp D} (d : OrthDec T A B) (S : HSp D) : Prop where

  box_theta : ∀ fA fB, IsThetaFunO ψ S A fA → IsThetaFunO ψ S B fB → IsThetaFunO ψ S T (d.boxT S fA fB)

  box_zero : ∀ fA fB, d.boxT S fA fB 0 = fA 0 * fB 0

  heis_box : ∀ fA fB,
    (∀ u, heisO ψ S T ((d.resT S).symm (u, 0)) (d.boxT S fA fB) = d.boxT S (heisO ψ S A u fA) fB) ∧
    ∀ v, heisO ψ S T ((d.resT S).symm (0, v)) (d.boxT S fA fB) = d.boxT S fA (heisO ψ S B v fB)

  slice_theta : ∀ f, IsThetaFunO ψ S T f →
    (∀ v, IsThetaFunO ψ S A fun u => f ((d.resT S).symm (u, v))) ∧
    ∀ u, IsThetaFunO ψ S B fun v => f ((d.resT S).symm (u, v))

  dense : ∀ f, IsThetaFunO ψ S T f → UnifLimit (prodSpan (d.resT S) (IsThetaFunO ψ S A) (IsThetaFunO ψ S B)) f

  om_box : ∀ (χS χA χB : Chr D) (omT : Rep S T) (omA : Rep S A) (omB : Rep S B),
    IsWeilDatumO ψ S T χS (χA * χB) omT → IsWeilDatumO ψ S A χS χA omA → IsWeilDatumO ψ S B χS χB omB →
    ∀ g a b fA fB, IsThetaFunO ψ S A fA → IsThetaFunO ψ S B fB →
      omT (g, d.emb (a, b)) (d.boxT S fA fB) = d.boxT S (omA (g, a) fA) (omB (g, b) fB)

  om_slice : ∀ (χS χA χB : Chr D) (omT : Rep S T) (omA : Rep S A) (omB : Rep S B),
    IsWeilDatumO ψ S T χS (χA * χB) omT → IsWeilDatumO ψ S A χS χA omA → IsWeilDatumO ψ S B χS χB omB →
    ∀ g a b f, IsThetaFunO ψ S T f → ∀ v,
      IsThetaFunO ψ S A (fun u' => omB (g, b) (fun v' => f ((d.resT S).symm (u', v'))) v) ∧
      ∀ u, omT (g, d.emb (a, b)) f ((d.resT S).symm (u, v)) =
        omA (g, a) (fun u' => omB (g, b) (fun v' => f ((d.resT S).symm (u', v'))) v) u
def cj {X Y : Type} (e : Y → X) (f : X → ℂ) : Y → ℂ := fun y => starRingEnd ℂ (f (e y))
theorem cj_cj {X Y : Type} (e : Y → X) (e' : X → Y) (h : ∀ x, e (e' x) = x) (f : X → ℂ) : cj e' (cj e f) = f := by
  funext x; simp [cj, h]
def cjEnd {X Y : Type} (e : Y ≃ X) : Module.End ℂ (X → ℂ) →* Module.End ℂ (Y → ℂ) where
  toFun L :=
    { toFun := fun f => cj e (L (cj e.symm f))
      map_add' := fun f f' => by
        have : cj e.symm (f + f') = cj e.symm f + cj e.symm f' := by funext x; simp [cj]
        rw [this, map_add]; funext y; simp [cj]
      map_smul' := fun c f => by
        have : cj e.symm (c • f) = starRingEnd ℂ c • cj e.symm f := by funext x; simp [cj]
        rw [this, map_smul]; funext y; simp [cj] }
  map_one' := LinearMap.ext fun f => cj_cj e.symm e e.symm_apply_apply f
  map_mul' L L' := LinearMap.ext fun f => by
    show cj e (L (L' (cj e.symm f))) = cj e (L (cj e.symm (cj e (L' (cj e.symm f)))))
    rw [cj_cj e e.symm e.apply_symm_apply]
theorem cjEnd_cj {X Y : Type} (e : Y ≃ X) (L : Module.End ℂ (X → ℂ)) (f : X → ℂ) : cjEnd e L (cj e f) = cj e (L f) := by
  show cj e (L (cj e.symm (cj e f))) = _
  rw [cj_cj e e.symm e.apply_symm_apply]
def conjTarget {S T : HSp D} (om : Rep S T) : Rep S (negSp T) :=
  (cjEnd (Equiv.refl (WO S T))).comp (om.comp ((MonoidHom.id _).prodMap (negGA T).symm.toMonoidHom))
def conjSource {S T : HSp D} (om : Rep S T) : Rep (negSp S) T :=
  (cjEnd (Equiv.refl (WO S T))).comp (om.comp ((negGA S).symm.toMonoidHom.prodMap (MonoidHom.id _)))
def dagger (S T : HSp D) (x : WO S T) : WO T S := giA S ⬝ (adj x ⬝ gA T)
theorem dagger_dagger (S T : HSp D) (x : WO S T) : dagger T S (dagger S T x) = x := by
  simp only [dagger, adj_mul, adj_adj, adj_gA, adj_giA, Matrix.mul_assoc, giA_mul_gA, Matrix.mul_one, giA_gA_cancel]
def daggerEquiv (S T : HSp D) : WO T S ≃ WO S T where
  toFun := dagger T S
  invFun := dagger S T
  left_inv := dagger_dagger T S
  right_inv := dagger_dagger S T
def conjAdjoint {S T : HSp D} (om : Rep S T) : Rep T S :=
  (cjEnd (daggerEquiv S T)).comp (om.comp (MulEquiv.prodComm : GA D T × GA D S ≃* GA D S × GA D T).toMonoidHom)
structure ConjAdjoint (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) : Prop where

  theta_neg : ∀ f : WO S T → ℂ, (IsThetaFunO ψ S (negSp T) (cj id f) ↔ IsThetaFunO ψ S T f) ∧
    (IsThetaFunO ψ (negSp S) T (cj id f) ↔ IsThetaFunO ψ S T f)

  heis_neg : ∀ (w : WO S T) (f : WO S T → ℂ), heisO ψ S (negSp T) w (cj id f) = cj id (heisO ψ S T w f) ∧
    heisO ψ (negSp S) T w (cj id f) = cj id (heisO ψ S T w f)

  conj_target : ∀ (χS χT : Chr D) (om : Rep S T), IsWeilDatumO ψ S T χS χT om →
    IsWeilDatumO ψ S (negSp T) χS⁻¹ χT⁻¹ (conjTarget om) ∧
    ∀ om' : Rep S (negSp T), IsWeilDatumO ψ S (negSp T) χS⁻¹ χT⁻¹ om' → ∀ g h f, IsThetaFunO ψ S T f →
      om' (g, negGA T h) (cj id f) = cj id (om (g, h) f)

  conj_source : ∀ (χS χT : Chr D) (om : Rep S T), IsWeilDatumO ψ S T χS χT om →
    IsWeilDatumO ψ (negSp S) T χS⁻¹ χT⁻¹ (conjSource om) ∧
    ∀ om' : Rep (negSp S) T, IsWeilDatumO ψ (negSp S) T χS⁻¹ χT⁻¹ om' → ∀ g h f, IsThetaFunO ψ S T f →
      om' (negGA S g, h) (cj id f) = cj id (om (g, h) f)

  sympl_dagger : ∀ x y : WO S T, symplO T S (dagger S T x) (dagger S T y) = -symplO S T x y

  act_dagger : ∀ g h (x : WO S T), dagger S T (actO S T g h x) = actO T S h g (dagger S T x)

  theta_dagger : ∀ f : WO S T → ℂ, IsThetaFunO ψ T S (cj (dagger T S) f) ↔ IsThetaFunO ψ S T f

  heis_dagger : ∀ (w : WO S T) (f : WO S T → ℂ),
    heisO ψ T S (dagger S T w) (cj (dagger T S) f) = cj (dagger T S) (heisO ψ S T w f)

  conj_adjoint : ∀ (χS χT : Chr D) (om : Rep S T), IsWeilDatumO ψ S T χS χT om →
    IsWeilDatumO ψ T S χT χS (conjAdjoint om) ∧
    ∀ om' : Rep T S, IsWeilDatumO ψ T S χT χS om' → ∀ g h f, IsThetaFunO ψ S T f →
      om' (h, g) (cj (dagger T S) f) = cj (dagger T S) (om (g, h) f)
def TensorRule (D : D7) : Prop :=
  ∀ ψ : AddChar (AF D.host.F) ℂ, IsStdChar D ψ (-1) →
    (∀ (S A B : HSp D) (d : OrthDec S A B) (T : HSp D), TensorSource ψ d T) ∧
    (∀ (T A B : HSp D) (d : OrthDec T A B) (S : HSp D), TensorTarget ψ d S) ∧
    ∀ S T : HSp D, ConjAdjoint ψ S T
example {S T : HSp D} (om : Rep S T) (g : GA D S) (h : GA D T) (f : WO S T → ℂ) :
    conjTarget om (g, negGA T h) (cj id f) = cj id (om (g, h) f) := by
  have := cjEnd_cj (Equiv.refl (WO S T)) (om (g, h)) f
  simpa [conjTarget] using this
example {S T : HSp D} (om : Rep S T) (g : GA D S) (h : GA D T) (f : WO S T → ℂ) :
    conjAdjoint om (h, g) (cj (dagger T S) f) = cj (dagger T S) (om (g, h) f) :=
  cjEnd_cj (daggerEquiv S T) (om (g, h)) f
example (S T : HSp D) (g : GA D S) (h : GA D T) (x : WO S T) :
    dagger S T (actO S T g h x) = actO T S h g (dagger S T x) := by
  simp only [dagger, actO_eq, adj_mul, mt_inv S g, mt_inv T h, adj_adj, adj_gA, adj_giA, Matrix.mul_assoc,
    giA_gA_cancel, gA_giA_cancel]
example (χA χB χT : Chr D) (x x' y : (AE D)ˣ) :
    splitFacO (χA * χB) χT (x * x') y = splitFacO χA χT x y * splitFacO χB χT x' y := by
  simp only [splitFacO, map_mul, MonoidHom.mul_apply, _root_.mul_inv_rev]
  ac_rfl
end GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger
end


