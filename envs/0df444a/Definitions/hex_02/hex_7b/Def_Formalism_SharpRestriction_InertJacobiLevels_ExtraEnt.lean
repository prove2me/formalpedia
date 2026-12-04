-- Prove2me | Definitions.hex_02.hex_7b.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraEnt
-- name    : Formalism_SharpRestriction_InertJacobiLevels_ExtraEnt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T10:05:21.276687+00:00
-- url     : https://prove2.me/theorems/027b98de-305d-5152-9d69-1734a677988b
-- title:
--   Extra Ent
-- statement:
--   Definitions and structural lemmas for Extra Ent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraEnt.lean

import Definitions.hex_c7.hex_ee.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraKer
import Definitions.hex_42.hex_a8.Def_Formalism_SharpRestriction_InertJacobiLevels_ResCharConj
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_21.hex_f1.Def_Formalism_LocalRingCardinality_DataNChTie
import Definitions.hex_cd.hex_80.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsHomOfBasis
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_08.hex_cb.Thm_P2M_Formalism_BasicNotions_Examples__exists_iK_ccbc807f314a
import Theorems.hex_57.hex_5b.Thm_P2M_Formalism_BasicNotions_Examples__exists_placeEmb_e5b5609c88bc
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
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
namespace Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.MainNotions.G NumberField IsDedekindDomain
structure PlEmb (D : D7) where
  lam : ∀ w : D.what₂.places.Pl, (algebraicClosure ℚ ℂ) →+* ℂ_[D.what₂.places.resChar w]
  iL : ∀ w : D.what₂.places.Pl, D.what₂.LL →+* ℂ_[D.what₂.places.resChar w]
  iL_spec : ∀ w x, ∃ hx : D.what₂.embLL x ∈ algebraicClosure ℚ ℂ, iL w x = lam w ⟨D.what₂.embLL x, hx⟩
  iL_int : ∀ w x, x ∈ intW D.what₂.places w ↔ ‖iL w x‖ ≤ 1
def plEmb (D : D7) : PlEmb D where
  lam := fun w => (Examples₂.exists_placeEmb D w).choose
  iL := fun w => (Examples₂.exists_placeEmb D w).choose_spec.choose
  iL_spec := fun w => (Examples₂.exists_placeEmb D w).choose_spec.choose_spec.1
  iL_int := fun w => (Examples₂.exists_placeEmb D w).choose_spec.choose_spec.2
def entZero (D : D7) (Dx : DivX D) (Tw : TwForms D) (PE : PlEmb D) [∀ u μ i, IsEmpty ((D.chTw u μ).Y i)]
    [∀ u μ j, IsEmpty ((D.chTw u μ).cls (j + 1))] : KerEnt D Dx Tw where
  lam := PE.lam
  iL := PE.iL
  iL_lam := fun w x => by
    obtain ⟨hx, h⟩ := PE.iL_spec w x
    unfold lamV
    rw [dif_pos hx, h]
  iL_int := PE.iL_int
  Th := fun _ _ _ _ _ _ => 0
  VQ := fun _ _ _ _ => PUnit
  ev := fun _ _ _ _ => 0
  ev_inj := fun _ _ _ _ _ _ _ => rfl
  prS := fun _ _ _ _ _ => 0
  prT := fun _ _ _ _ _ => 0
  prT_val := fun _ _ _ _ _ _ c' => isEmptyElim c'
  lat_S := fun u μ w _ i _ φ =>
    ⟨fun _ => ⟨by
        rw [show φ = 0 from funext fun _ => funext fun y => isEmptyElim y]
        exact Submodule.zero_mem _, fun c => ⟨0, funext fun y => isEmptyElim y, fun _ => by simp⟩⟩,
      fun _ => ⟨0, Submodule.zero_mem _, funext fun _ => funext fun y => isEmptyElim y⟩⟩
  levelFree_lattice_condition := fun u μ w _ i _ φ =>
    ⟨fun _ => ⟨by
        rw [show φ = 0 from funext fun _ => funext fun y => isEmptyElim y]
        exact Submodule.zero_mem _, fun c' => isEmptyElim c'⟩,
      fun _ => ⟨0, Submodule.zero_mem _, funext fun _ => funext fun y => isEmptyElim y⟩⟩
  un := fun _ _ _ _ _ _ => 1
  un_ne := fun _ _ _ _ _ _ => one_ne_zero
  kform := fun _ _ _ _ _ _ _ c' => isEmptyElim c'
section Ker
variable (D : D7) (Gt : GatTies D) [∀ u j, Subsingleton ((D.fm u).lat j).V]
  (hM : ∀ u w h, (D.gat u w h).M = ⊥)
  (S : ∀ u w (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)), ServedEmb D u w h)
  (Tw : TwForms D) [∀ u μ j, Subsingleton ((Tw.fm u μ).lat j).V] (PE : PlEmb D)
  (u : D.what₂.Word) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
  {Fl : Fills (D.gat u w h)} {Lv : Levels Fl} (Ch : Chain Lv)
def kerZeroE [∀ j, IsEmpty ((D.chTw u (D.what₂.muAt w)).cls (j + 1))]
    [∀ j, IsEmpty (Lv.compS j)] (ht : Fl.t = D.R.t) (hm : Fl.mm = D.R.m)
    (e : (D.gat u w h).comp ≃ (D.chTw u (D.what₂.muAt w)).cls 0)
    (htr : ∀ (c : (D.gat u w h).comp) (L L' : (D.gat u w h).P.Tup), (D.gat u w h).P.IsLatTup L →
      (D.gat u w h).P.IsLatTup L' → ∃ γ : ((D.gat u w h).lev c).Γ, L' = ((D.gat u w h).lev c).smul γ L)
    (hex : ∃ L : (D.gat u w h).P.Tup, (D.gat u w h).P.IsLatTup L) :
    LocalToGlobal₂ D Gt (latCmpZero D hM S) Tw u w h Ch :=
  { kerZero D Gt hM S Tw u w h Ch ht hm e htr hex with
    lam := PE.lam w
    iK := (Examples₂.exists_iK (S u w h).iLL (S u w h).iK (PE.iL w)).choose
    iLL_lam := fun x hx => by
      obtain ⟨_, h2⟩ := PE.iL_spec w x
      exact ((Examples₂.exists_iK (S u w h).iLL (S u w h).iK (PE.iL w)).choose_spec x).trans h2 }
end Ker
def thDataZero (D : D7) : ThData D where
  xd0 := fun _ _ _ => ∅
  thetaBase_invariant_action := fun _ _ _ _ h => absurd h (Set.notMem_empty _)
end Formalism.MainNotions.Inhab
end


