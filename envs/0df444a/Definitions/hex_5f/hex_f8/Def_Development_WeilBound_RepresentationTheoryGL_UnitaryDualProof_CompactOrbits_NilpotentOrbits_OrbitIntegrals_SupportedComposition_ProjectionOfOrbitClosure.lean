-- Prove2me | Definitions.hex_5f.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_SupportedComposition_ProjectionOfOrbitClosure
-- name    : Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_SupportedComposition_ProjectionOfOrbitClosure
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T07:52:48.239445+00:00
-- url     : https://prove2.me/theorems/5ff88961-160c-53c4-bcf5-6d3df59bdc7e
-- title:
--   Projection Of Orbit Closure
-- statement:
--   Definitions and structural lemmas for Projection Of Orbit Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/SupportedComposition/ProjectionOfOrbitClosure.lean

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_87.hex_0e.Thm_GlobalTheory_SplitWeil_secondCountable
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_62.hex_0a.Thm_GroundTheory_Automorphic_ContragredientTranspose_ContCoeff_add
import Theorems.hex_1b.hex_c3.Thm_GroundTheory_Automorphic_ContragredientTranspose_transposeHomeo_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_07.hex_c4.Thm_GroundTheory_Automorphic_Whittaker_GoodPiece_smul
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GroundTheory.Automorphic.ContragredientTranspose.transposeHomeo_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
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
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil Set Polynomial
namespace PositivityTheory.RgUd.T.Nil.Orb.Oasm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
section Alg
variable (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
theorem qZ_add (x x' : Matrix (Fin n) (Fin n) k) : qZ Z (x + x') = qZ Z x + qZ Z x' := by
  funext i; simp [qZ, mul_add, trace_add]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
theorem qZ_smul (a : k) (x : Matrix (Fin n) (Fin n) k) : qZ Z (a • x) = a • qZ Z x := by
  funext i; simp [qZ, trace_smul]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
theorem qZ_sub (x x' : Matrix (Fin n) (Fin n) k) : qZ Z (x - x') = qZ Z x - qZ Z x' := by
  funext i; simp [qZ, mul_sub, trace_sub]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
theorem mem_Bz_of_mem (hZ : CR Z) {a : Matrix (Fin n) (Fin n) k} (ha : a ∈ Z) : a ∈ Bz Z :=
  fun b hb => hZ.1 b hb a ha
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
theorem eq_zero_of_nilp (hZ : CR Z) {a : Matrix (Fin n) (Fin n) k} (ha : a ∈ Z) (h : IsNilpotent a) : a = 0 := by
  haveI := hZ.2
  obtain ⟨m, hm⟩ := h
  have h' : IsNilpotent (⟨a, ha⟩ : Z) := ⟨m, Subtype.ext (by simpa using hm)⟩
  exact congrArg Subtype.val (IsNilpotent.eq_zero h')
variable {Z}
theorem qZ_Z_exists (h2 : FibZN (k := k)) (hZ : CR Z) (y : Fin (Module.finrank k Z) → k) : ∃ c ∈ Z, qZ Z c = y := by
  obtain ⟨c, hc, hcy, -⟩ := h2 n Z hZ y
  exact ⟨c, hc, hcy⟩
theorem qZ_Z_inj (h2 : FibZN (k := k)) (hZ : CR Z) {c c' : Matrix (Fin n) (Fin n) k} (hc : c ∈ Z) (hc' : c' ∈ Z)
    (h : qZ Z c = qZ Z c') : c = c' := by
  obtain ⟨d, hd, -, hiff⟩ := h2 n Z hZ (qZ Z c)
  have n1 : IsNilpotent (c - d) := (hiff c (mem_Bz_of_mem Z hZ hc)).1 ⟨rfl, c, hc, by simp⟩
  have n2 : IsNilpotent (c' - d) := (hiff c' (mem_Bz_of_mem Z hZ hc')).1 ⟨h.symm, c', hc', by simp⟩
  have z1 := eq_zero_of_nilp Z hZ (Z.sub_mem hc hd) n1
  have z2 := eq_zero_of_nilp Z hZ (Z.sub_mem hc' hd) n2
  rw [sub_eq_zero] at z1 z2
  rw [z1, z2]
theorem piZ_spec (h2 : FibZN (k := k)) (hZ : CR Z) (x : Matrix (Fin n) (Fin n) k) :
    piZ Z x ∈ Z ∧ qZ Z (piZ Z x) = qZ Z x := by
  have h : ∃ c ∈ Z, qZ Z c = qZ Z x := qZ_Z_exists h2 hZ (qZ Z x)
  unfold piZ
  rw [dif_pos h]
  exact h.choose_spec
theorem piZ_eq_of (h2 : FibZN (k := k)) (hZ : CR Z) {x c : Matrix (Fin n) (Fin n) k} (hc : c ∈ Z)
    (h : qZ Z c = qZ Z x) : piZ Z x = c :=
  qZ_Z_inj h2 hZ (piZ_spec h2 hZ x).1 hc ((piZ_spec h2 hZ x).2.trans h.symm)
theorem piZ_qZ (h2 : FibZN (k := k)) (hZ : CR Z) {x x' : Matrix (Fin n) (Fin n) k} (h : qZ Z x = qZ Z x') :
    piZ Z x = piZ Z x' :=
  piZ_eq_of h2 hZ (piZ_spec h2 hZ x').1 (by rw [(piZ_spec h2 hZ x').2, h])
theorem qZ_sig (h2 : FibZN (k := k)) (hZ : CR Z) (t : kˣ) (x : Matrix (Fin n) (Fin n) k) :
    qZ Z (piZ Z x + (t : k) • (x - piZ Z x)) = qZ Z x := by
  rw [qZ_add, qZ_smul, qZ_sub, (piZ_spec h2 hZ x).2, sub_self, smul_zero, add_zero]
theorem sig_sig (h2 : FibZN (k := k)) (hZ : CR Z) (t : kˣ) (p : Sp k n) : sig Z t⁻¹ (sig Z t p) = p := by
  have e := piZ_qZ h2 hZ (qZ_sig h2 hZ t p.1)
  simp only [sig, e]
  refine Prod.ext ?_ rfl
  simp only [Units.val_inv_eq_inv_val]
  rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ t.ne_zero, one_smul, add_sub_cancel]
end Alg
section Top
local instance t2SpaceLocalField : T2Space k := GlobalTheory.SplitWeil.t2Space k
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in
theorem continuous_qZ [IsTopologicalRing k] : Continuous (qZ Z) :=
  continuous_pi fun _ => (continuous_const.matrix_mul continuous_id).matrix_trace
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in

def qLin (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : Z →ₗ[k] (Fin (Module.finrank k Z) → k) where
  toFun c := qZ Z c
  map_add' a b := by simp [qZ_add]
  map_smul' a b := by simp [qZ_smul]
theorem qLin_bij (h2 : FibZN (k := k)) (hZ : CR Z) : Function.Bijective (qLin Z) :=
  ⟨fun a b h => Subtype.ext (qZ_Z_inj h2 hZ a.2 b.2 h), fun y => by
      obtain ⟨c, hc, hcy⟩ := qZ_Z_exists h2 hZ y
      exact ⟨⟨c, hc⟩, hcy⟩⟩
def eZ (h2 : FibZN (k := k)) (hZ : CR Z) : (Fin (Module.finrank k Z) → k) →ₗ[k] Matrix (Fin n) (Fin n) k :=
  Z.val.toLinearMap ∘ₗ (LinearEquiv.ofBijective (qLin Z) (qLin_bij h2 hZ)).symm.toLinearMap
theorem eZ_mem (h2 : FibZN (k := k)) (hZ : CR Z) (y) : eZ h2 hZ y ∈ Z := by
  simp [eZ]
theorem qZ_eZ (h2 : FibZN (k := k)) (hZ : CR Z) (y) : qZ Z (eZ h2 hZ y) = y := by
  have := (LinearEquiv.ofBijective (qLin Z) (qLin_bij h2 hZ)).apply_symm_apply y
  rw [LinearEquiv.ofBijective_apply] at this
  exact this
theorem piZ_eq_eZ (h2 : FibZN (k := k)) (hZ : CR Z) (x) : piZ Z x = eZ h2 hZ (qZ Z x) :=
  piZ_eq_of h2 hZ (eZ_mem h2 hZ _) (qZ_eZ h2 hZ _)
theorem continuous_piZ (h2 : FibZN (k := k)) (hZ : CR Z) : Continuous (piZ Z) := by
  have e : piZ Z = fun x => eZ h2 hZ (qZ Z x) := funext (piZ_eq_eZ h2 hZ)
  rw [e]
  have hs : ∀ y, eZ h2 hZ y = ∑ i, y i • eZ h2 hZ (fun j => if i = j then 1 else 0) :=
    fun y => LinearMap.pi_apply_eq_sum_univ (eZ h2 hZ) y
  have hc : Continuous (eZ h2 hZ) := by
    rw [show (eZ h2 hZ : _ → _) = fun y => ∑ i, y i • eZ h2 hZ (fun j => if i = j then 1 else 0) from funext hs]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const
  exact hc.comp continuous_qZ
theorem continuous_sig (h2 : FibZN (k := k)) (hZ : CR Z) (t : kˣ) : Continuous (sig Z t) := by
  have hp := continuous_piZ h2 hZ
  have hf : Continuous (fun p : Sp k n => p.1) := continuous_fst
  have hs : Continuous (fun p : Sp k n => p.2) := continuous_snd
  unfold sig
  exact ((hp.comp hf).add ((continuous_const : Continuous (fun _ : Sp k n => (t : k))).smul
    (hf.sub (hp.comp hf)))).prodMk hs
def sigH (h2 : FibZN (k := k)) (hZ : CR Z) (t : kˣ) : Sp k n ≃ₜ Sp k n where
  toFun := sig Z t
  invFun := sig Z t⁻¹
  left_inv p := sig_sig h2 hZ t p
  right_inv p := by simpa using sig_sig h2 hZ t⁻¹ p
  continuous_toFun := continuous_sig h2 hZ t
  continuous_invFun := continuous_sig h2 hZ t⁻¹
end Top
section Sets
local instance instT2k' : T2Space k := GlobalTheory.SplitWeil.t2Space k
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
def C0 (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (c : Matrix (Fin n) (Fin n) k) : Set (Sp k n) :=
  {q | q.1 ∈ Bz Z ∧ IsNilpotent (q.1 - c)}
end Sets
section Supp
local instance instT2k'' : T2Space k := GlobalTheory.SplitWeil.t2Space k
local instance instTDk : TotallyDisconnectedSpace k := GroundTheory.Automorphic.Whittaker.totallyDisconnectedSpace_localField
local instance instSCk : SecondCountableTopology k := GlobalTheory.SplitWeil.secondCountable k
local instance instTDM : TotallyDisconnectedSpace (Matrix (Fin n) (Fin n) k) :=
  inferInstanceAs (TotallyDisconnectedSpace (Fin n → Fin n → k))
local instance instSCM : SecondCountableTopology (Matrix (Fin n) (Fin n) k) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → k))
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
example : LocallyCompactSpace (Sp k n) := inferInstance
example : TotallyDisconnectedSpace (Sp k n) := inferInstance
example : LocallyCompactSpace (GL (Fin n) k) := inferInstance
example : SecondCountableTopology (Matrix (Fin n) (Fin n) k) := inferInstance
end Supp
section Baire
local instance instT2k3 : T2Space k := GlobalTheory.SplitWeil.t2Space k
local instance instSCk3 : SecondCountableTopology k := GlobalTheory.SplitWeil.secondCountable k
local instance instSCM3 : SecondCountableTopology (Matrix (Fin n) (Fin n) k) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → k))
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
theorem act_snd_ne {g : GL (Fin n) k} {q : Sp k n} (hq : q.2 ≠ 0) : (act g q).2 ≠ 0 := by
  intro h
  apply hq
  have := congrArg (fun w => g⁻¹.val *ᵥ w) h
  simpa [act, Matrix.mulVec_mulVec, ← Units.val_mul] using this
def actU (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) : MulAction (GzS Z) (UU : Set (Sp k n)) where
  smul g q := ⟨act g.1 q.1, act_snd_ne (q := q.1) q.2⟩
  one_smul q := Subtype.ext (act_one q.1)
  mul_smul g h q := Subtype.ext (act_mul g.1 h.1 q.1)
end Baire
section Main
local instance instT2k5 : T2Space k := GlobalTheory.SplitWeil.t2Space k
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
end Main
section Final
local instance instT2k6 : T2Space k := GlobalTheory.SplitWeil.t2Space k
end Final
end PositivityTheory.RgUd.T.Nil.Orb.Oasm


