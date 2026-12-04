-- Prove2me | Definitions.hex_1c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryFrameDual
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryFrameDual
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T18:07:26.768392+00:00
-- url     : https://prove2.me/theorems/1cf2baa7-2fe6-53a3-bfe0-169b327172ab
-- title:
--   Exists Unitary Frame Dual
-- statement:
--   Definitions and structural lemmas for Exists Unitary Frame Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitaryFrameDual.lean

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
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
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
namespace GlobalTheory.UnipFrame
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
section Form
variable (H : HermSp M V)
def hL (y : V) : V →ₗ[E] E where
  toFun x := H.h x y
  map_add' x x' := H.h_add_left x x' y
  map_smul' a x := H.h_smul_left a x y
@[simp] lemma hL_apply (x y : V) : hL H y x = H.h x y := rfl
lemma h_sub_left (x x' y : V) : H.h (x - x') y = H.h x y - H.h x' y := map_sub (hL H y) x x'
lemma h_sum_left {ι : Type} (s : Finset ι) (g : ι → V) (y : V) :
    H.h (∑ i ∈ s, g i) y = ∑ i ∈ s, H.h (g i) y := map_sum (hL H y) g s
lemma cj_ite (p : Prop) [Decidable p] : M.L.cj (if p then (1 : E) else 0) = if p then 1 else 0 := by
  split_ifs <;> simp
end Form
section Frame
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
lemma e_e (a b : Fin r) : H.h (Fr.f a.castSucc) (Fr.f b.castSucc) = 0 :=
  Fr.h_iso _ _ (Or.inl (Fin.castSucc_lt_last a).ne)
lemma es_e (a b : Fin r) : H.h (Fr.es a) (Fr.f b.castSucc) = if b = a then 1 else 0 := by
  rw [H.h_herm (Fr.f b.castSucc) (Fr.es a), Fr.h_es b a, cj_ite]
def InW (v : V) : Prop := ∀ a, H.h v (Fr.f a.castSucc) = 0 ∧ H.h v (Fr.es a) = 0
lemma prF_eq (v : V) : Fr.prF v =
    v - ∑ a, H.h v (Fr.es a) • Fr.f a.castSucc - ∑ a, H.h v (Fr.f a.castSucc) • Fr.es a := rfl
lemma prF_e (b : Fin r) : Fr.prF (Fr.f b.castSucc) = 0 := by
  rw [prF_eq]; simp [Fr.h_es, e_e]
end Frame
section Elem
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r) (y : Fin r → V)
def prL : V →ₗ[E] V :=
  LinearMap.id - ∑ a, (hL H (Fr.es a)).smulRight (Fr.f a.castSucc) -
    ∑ a, (hL H (Fr.f a.castSucc)).smulRight (Fr.es a)
lemma prL_apply (v : V) : prL Fr v = Fr.prF v := by
  simp [prL, prF_eq]
def Nl : V →ₗ[E] V :=
  ∑ a, (hL H (Fr.f a.castSucc)).smulRight (y a - Fr.es a) -
    ∑ j, ((hL H (y j)).comp (prL Fr)).smulRight (Fr.f j.castSucc)
lemma Nl_apply (v : V) : Nl Fr y v = ∑ a, H.h v (Fr.f a.castSucc) • (y a - Fr.es a) -
    ∑ j, H.h (Fr.prF v) (y j) • Fr.f j.castSucc := by
  simp [Nl, prL_apply]
variable (hy1 : ∀ a b, H.h (y a) (Fr.f b) = if b = a.castSucc then 1 else 0)
  (hy2 : ∀ a b, H.h (y a) (y b) = 0)
include hy1 in
lemma ye (a b : Fin r) : H.h (y a) (Fr.f b.castSucc) = if b = a then 1 else 0 := by
  rw [hy1]; simp [Fin.castSucc_inj]
lemma Nl_e (b : Fin r) : Nl Fr y (Fr.f b.castSucc) = 0 := by
  rw [Nl_apply, prF_e]; simp [e_e, HermSp.h_zero_left]
lemma Nl_perp {v : V} (hv : ∀ b : Fin r, H.h v (Fr.f b.castSucc) = 0) :
    Nl Fr y v = -∑ j, H.h (Fr.prF v) (y j) • Fr.f j.castSucc := by
  rw [Nl_apply]; simp [hv]
include hy1 in
lemma Nl_orth (v : V) (b : Fin r) : H.h (Nl Fr y v) (Fr.f b.castSucc) = 0 := by
  rw [Nl_apply, h_sub_left, h_sum_left, h_sum_left]
  simp [H.h_smul_left, h_sub_left, ye Fr y hy1, es_e, e_e]
include hy1 in
lemma Nl_cube : Nl Fr y * Nl Fr y * Nl Fr y = 0 := by
  ext v
  simp only [Module.End.mul_apply, LinearMap.zero_apply]
  have h := Nl_perp Fr y (v := Nl Fr y v) (Nl_orth Fr y hy1 v)
  rw [h, map_neg, map_sum]
  simp [Nl_e]
include hy1 in
lemma inv_left : (1 + Nl Fr y) * (1 - Nl Fr y + Nl Fr y * Nl Fr y) = 1 := by
  have : (1 + Nl Fr y) * (1 - Nl Fr y + Nl Fr y * Nl Fr y) = 1 + Nl Fr y * Nl Fr y * Nl Fr y := by
    noncomm_ring
  rw [this, Nl_cube Fr y hy1, add_zero]
include hy1 in
lemma inv_right : (1 - Nl Fr y + Nl Fr y * Nl Fr y) * (1 + Nl Fr y) = 1 := by
  have : (1 - Nl Fr y + Nl Fr y * Nl Fr y) * (1 + Nl Fr y) = 1 + Nl Fr y * Nl Fr y * Nl Fr y := by
    noncomm_ring
  rw [this, Nl_cube Fr y hy1, add_zero]
def nE : V ≃ₗ[E] V :=
  LinearEquiv.ofLinear (1 + Nl Fr y) (1 - Nl Fr y + Nl Fr y * Nl Fr y) (inv_left Fr y hy1) (inv_right Fr y hy1)
end Elem
section Unit
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r) (y : Fin r → V)
  (hy1 : ∀ a b, H.h (y a) (Fr.f b) = if b = a.castSucc then 1 else 0)
  (hy2 : ∀ a b, H.h (y a) (y b) = 0)
include hy1
end Unit
end GlobalTheory.UnipFrame


