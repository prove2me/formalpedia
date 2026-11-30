-- Prove2me | Definitions.hex_9d.hex_50.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_EventuallyMemLat
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:50:30.938839+00:00
-- url     : https://prove2.me/theorems/9d509ebb-5622-575a-b58f-2a676da24224
-- title:
--   Eventually Mem Lat
-- statement:
--   Definitions and structural lemmas for Eventually Mem Lat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/HermitianForms/UnitaryLattices/IsotropicAtoms/EventuallyMemLat.lean

import Definitions.hex_1e.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_IsotropicAtoms_InvSmulEqOfSmulEq
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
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
import Theorems.hex_dd.hex_e2.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_add
import Theorems.hex_7b.hex_08.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_avg
import Theorems.hex_d1.hex_27.Thm_PositivityTheory_RgUd_Form_U_Atom_avg_smul
import Theorems.hex_38.hex_27.Thm_PositivityTheory_RgUd_Form_U_Atom_continuous_one_char
import Theorems.hex_34.hex_8e.Thm_PositivityTheory_RgUd_Form_U_Atom_det_unip
import Theorems.hex_cf.hex_c1.Thm_PositivityTheory_RgUd_Form_U_Atom_exists_lat_mem
import Theorems.hex_d3.hex_60.Thm_PositivityTheory_RgUd_Form_U_Atom_form_avg
import Theorems.hex_3a.hex_1a.Thm_PositivityTheory_RgUd_Form_U_Atom_isCompact_sup
import Theorems.hex_9d.hex_09.Thm_PositivityTheory_RgUd_Form_U_Atom_unip_mem_Mir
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
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir Filter Topology
namespace PositivityTheory.RgUd.Form.U.Atom
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.U
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
section Lat
instance instNonemptyLat (m : ℕ) : Nonempty {A : AddSubgroup (Fin (m + 1) → k) // IsLat A} := by
  obtain ⟨A, h1, h2, -⟩ := exists_lat_mem (k := k) (m + 1) 0
  exact ⟨⟨A, h1, h2⟩⟩
instance instDirectedLat (m : ℕ) : IsDirected {A : AddSubgroup (Fin (m + 1) → k) // IsLat A} (· ≤ ·) :=
  ⟨fun a b => ⟨⟨a.1 ⊔ b.1, isCompact_sup _ _ a.2.1 b.2.1, AddSubgroup.isOpen_mono le_sup_left a.2.2⟩,
    le_sup_left (a := a.1), le_sup_right (b := b.1)⟩⟩
end Lat
theorem nabs_one' : nabs k (1 : kˣ) = 1 := by
  simp [GlobalTheory.SplitWeil.nabs]
theorem bessel {V : Type} [AddCommGroup V] [Module ℂ V] (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (hB : IsPsd B) (x e : V)
    (h1 : B e e = B e x) (h2 : B x e = B e x) : (B e x).re ≤ (B x x).re := by
  have key : B x x = B e e + B (x - e) (x - e) := by
    have hx : x = e + (x - e) := by abel
    conv_lhs => rw [hx]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    rw [h1, h2]
    ring
  rw [key, ← h1, Complex.add_re]
  linarith [hB.2 (x - e)]
section Common
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
theorem colInv (hB : MirEq π (m + 1) h s B) (x : Fin (m + 1) → k) (v w : V) :
    B (π (colEl k m N h x) v) (π (colEl k m N h x) w) = B v w := by
  have := hB (unip k (m + 1) (Multiplicative.ofAdd x)) (unip_mem_Mir m x) v w
  rw [det_unip, nabs_one', Real.one_rpow, Complex.ofReal_one, one_mul] at this
  exact this
local notation "P" => avg (1 : AddChar k Circle) h π 0
variable (hπ : IsSmooth π)
include hπ
theorem P_add {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (v w : V) : P A (v + w) = P A v + P A w :=
  avg_add h π 1 continuous_one_char hπ 0 hA v w
theorem P_smul {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (c : ℂ) (v : V) : P A (c • v) = c • P A v :=
  avg_smul h π 1 continuous_one_char hπ 0 hA c v
theorem wirtinger_sub {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (v w : V) : P A (v - w) = P A v - P A w := by
  rw [sub_eq_add_neg, P_add hπ hA, ← neg_one_smul ℂ w, P_smul hπ hA, neg_one_smul, ← sub_eq_add_neg]
theorem P_mono {A A' : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (hA' : IsLat A') (hAA' : A ≤ A') (v : V) :
    P A' (P A v) = P A' v := by
  have := avg_avg h π 1 continuous_one_char hπ 0 0 hA hA' hAA' v
  rw [this, if_pos (fun _ _ => rfl)]
theorem P_idem {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (v : V) : P A (P A v) = P A v :=
  P_mono hπ hA hA le_rfl v
theorem P_form (hB : MirEq π (m + 1) h s B) {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (v w : V) :
    B (P A v) w = B v (P A w) :=
  form_avg h π 1 continuous_one_char hπ B (colInv hB) 0 hA v w
theorem P_sq (hB : MirEq π (m + 1) h s B) {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (v : V) :
    B (P A v) (P A v) = B (P A v) v := by
  rw [← P_form hπ hB hA, P_idem hπ hA]
end Common
section AtomCons
variable {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
local notation "P" => avg (1 : AddChar k Circle) h π 0
local notation "LT" => {A : AddSubgroup (Fin (m + 1) → k) // IsLat A}
variable (hπ : IsSmooth π) (hpsd : IsPsd B) (hB : MirEq π (m + 1) h s B)
include hπ hpsd hB
theorem q_im (A : LT) (v : V) : (B (P A.1 v) v).im = 0 := by
  have e := hpsd.1 (P A.1 v) (P A.1 v)
  rw [P_sq hπ hB A.2] at e
  have := congrArg Complex.im e
  rw [Complex.conj_im] at this
  linarith
theorem q_re_nonneg (A : LT) (v : V) : 0 ≤ (B (P A.1 v) v).re := by
  rw [← P_sq hπ hB A.2]
  exact hpsd.2 _
theorem q_anti (A A' : LT) (hle : A ≤ A') (v : V) : (B (P A'.1 v) v).re ≤ (B (P A.1 v) v).re := by
  have e1 : P A'.1 v = P A'.1 (P A.1 v) := (P_mono hπ A.2 A'.2 hle v).symm
  rw [← P_sq hπ hB A'.2 v, e1, P_sq hπ hB A'.2, ← P_sq hπ hB A.2 v]
  exact bessel B hpsd _ _ (P_sq hπ hB A'.2 _) (P_form hπ hB A'.2 _ _).symm
omit hpsd hB in
theorem P_pol (A : LT) (v w : V) : B (P A.1 v) w =
    (B (P A.1 (v + w)) (v + w) - B (P A.1 (v - w)) (v - w) + Complex.I * B (P A.1 (v + Complex.I • w)) (v + Complex.I • w)
      - Complex.I * B (P A.1 (v - Complex.I • w)) (v - Complex.I • w)) / 4 := by
  rw [P_add hπ A.2, wirtinger_sub hπ A.2, P_add hπ A.2, wirtinger_sub hπ A.2, P_smul hπ A.2]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_smulₛₗ,
    smul_eq_mul, Complex.conj_I]
  linear_combination (B (P A.1 v) w - B (P A.1 w) v) / 2 * Complex.I_sq
def ell (v : V) : ℝ := ⨅ A : LT, (B (P A.1 v) v).re
theorem tendsto_q (v : V) : Tendsto (fun A : LT => B (P A.1 v) v) atTop (𝓝 ((ell (h := h) (π := π) (B := B) v : ℝ) : ℂ)) := by
  have hT : Tendsto (fun A : LT => (B (P A.1 v) v).re) atTop (𝓝 (ell (h := h) (π := π) (B := B) v)) :=
    tendsto_atTop_ciInf (fun A A' hle => q_anti hπ hpsd hB A A' hle v)
      ⟨0, by rintro _ ⟨A, rfl⟩; exact q_re_nonneg hπ hpsd hB A v⟩
  have e : (fun A : LT => B (P A.1 v) v) = fun A => (((B (P A.1 v) v).re : ℝ) : ℂ) :=
    funext fun A => Complex.ext (by simp) (by simp [q_im hπ hpsd hB A v])
  rw [e]
  exact (Complex.continuous_ofReal.tendsto _).comp hT
def lim₀ (v w : V) : ℂ :=
  (((ell (h := h) (π := π) (B := B) (v + w) : ℝ) : ℂ) - (ell (h := h) (π := π) (B := B) (v - w) : ℝ)
    + Complex.I * (ell (h := h) (π := π) (B := B) (v + Complex.I • w) : ℝ)
    - Complex.I * (ell (h := h) (π := π) (B := B) (v - Complex.I • w) : ℝ)) / 4
theorem tendsto_lim₀ (v w : V) :
    Tendsto (fun A : LT => B (P A.1 v) w) atTop (𝓝 (lim₀ (h := h) (π := π) (B := B) v w)) := by
  have := ((((tendsto_q hπ hpsd hB (v + w)).sub (tendsto_q hπ hpsd hB (v - w))).add
    ((tendsto_q hπ hpsd hB (v + Complex.I • w)).const_mul Complex.I)).sub
    ((tendsto_q hπ hpsd hB (v - Complex.I • w)).const_mul Complex.I)).div_const 4
  exact this.congr fun A => (P_pol hπ A v w).symm
def atomForm : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (lim₀ (h := h) (π := π) (B := B))
    (fun v₁ v₂ w => tendsto_nhds_unique (tendsto_lim₀ hπ hpsd hB (v₁ + v₂) w)
      (((tendsto_lim₀ hπ hpsd hB v₁ w).add (tendsto_lim₀ hπ hpsd hB v₂ w)).congr fun A => by
        rw [P_add hπ A.2, map_add, LinearMap.add_apply]))
    (fun c v w => tendsto_nhds_unique (tendsto_lim₀ hπ hpsd hB (c • v) w)
      (((tendsto_lim₀ hπ hpsd hB v w).const_mul c).congr fun A => by
        rw [P_smul hπ A.2, map_smul, LinearMap.smul_apply, smul_eq_mul]))
    (fun v w₁ w₂ => tendsto_nhds_unique (tendsto_lim₀ hπ hpsd hB v (w₁ + w₂))
      (((tendsto_lim₀ hπ hpsd hB v w₁).add (tendsto_lim₀ hπ hpsd hB v w₂)).congr fun A => by
        rw [map_add]))
    (fun c v w => tendsto_nhds_unique (tendsto_lim₀ hπ hpsd hB v (c • w))
      (((tendsto_lim₀ hπ hpsd hB v w).const_mul (starRingEnd ℂ c)).congr fun A => by
        rw [map_smulₛₗ, smul_eq_mul]))
end AtomCons
section AtomProps
variable {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
local notation "P" => avg (1 : AddChar k Circle) h π 0
local notation "LT" => {A : AddSubgroup (Fin (m + 1) → k) // IsLat A}
variable (hπ : IsSmooth π) (hpsd : IsPsd B) (hB : MirEq π (m + 1) h s B)
include hπ hpsd hB
end AtomProps
section Split
variable {ψ : AddChar k Circle} {m N : ℕ} {h : m + 2 ≤ N} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GL (Fin N) k) V} {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
local notation "LT" => {A : AddSubgroup (Fin (m + 1) → k) // IsLat A}
variable (hψ : Continuous ψ) (hπ : IsSmooth π) (hpsd : IsPsd B) (hB : MirEq π (m + 1) h s B)
include hψ hπ hpsd hB
end Split
end PositivityTheory.RgUd.Form.U.Atom


