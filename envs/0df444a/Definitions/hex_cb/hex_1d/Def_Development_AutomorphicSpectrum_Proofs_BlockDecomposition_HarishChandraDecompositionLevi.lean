-- Prove2me | Definitions.hex_cb.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarishChandraDecompositionLevi
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarishChandraDecompositionLevi
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T17:06:12.821148+00:00
-- url     : https://prove2.me/theorems/cb1da0fa-69b2-547e-b8ca-8a459d5f5389
-- title:
--   Harish Chandra Decomposition Levi
-- statement:
--   Definitions and structural lemmas for Harish Chandra Decomposition Levi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarishChandraDecompositionLevi.lean

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
import Definitions.hex_a2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdFamL
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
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
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_ff.hex_d8.Thm_Formalism_MainNotions_PrimeDegreeVariant_FamilyFreeObjectInputs_toK
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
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
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
open Finset
namespace GlobalTheory.CompanionTheory.RealHCLv
open PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel)
variable {n : ℕ}
abbrev FA (n : ℕ) : Type := FreeAlgebra ℂ (Bool × Fin n × Fin n)
abbrev lt (s : Bool) (a b : Fin n) : FA n := FreeAlgebra.ι ℂ (s, a, b)
inductive Rl : FA n → FA n → Prop
  | gl (s : Bool) (a b c d : Fin n) : Rl (lt s a b * lt s c d - lt s c d * lt s a b)
      ((if b = c then lt s a d else 0) - (if d = a then lt s c b else 0))
  | cm (a b c d : Fin n) : Rl (lt true a b * lt false c d) (lt false c d * lt true a b)
abbrev UE (n : ℕ) : Type := RingQuot (Rl (n := n))
def uL (s : Bool) (a b : Fin n) : UE n := RingQuot.mkAlgHom ℂ Rl (lt s a b)
theorem uL_gl (s : Bool) (a b c d : Fin n) : uL s a b * uL s c d - uL s c d * uL s a b =
    (if b = c then uL s a d else 0) - (if d = a then uL s c b else 0) := by
  have h := RingQuot.mkAlgHom_rel ℂ (Rl.gl s a b c d)
  simp only [map_sub, map_mul, apply_ite (RingQuot.mkAlgHom ℂ (Rl (n := n))), map_zero] at h
  exact h
theorem uL_cm (a b c d : Fin n) : uL true a b * uL false c d = uL false c d * uL true a b := by
  have h := RingQuot.mkAlgHom_rel ℂ (Rl.cm a b c d)
  simp only [map_mul] at h
  exact h
def EU (s : Bool) : Fin n → Fin n → Module.End ℂ (UE n) := fun a b => Algebra.lmul ℂ (UE n) (uL s a b)
theorem EU_gl (s : Bool) : GlRel (EU (n := n) s) := by
  intro a b c d
  have h := congrArg (Algebra.lmul ℂ (UE n)) (uL_gl s a b c d)
  simp only [map_sub, map_mul, apply_ite (Algebra.lmul ℂ (UE n)), map_zero] at h
  exact h
theorem EU_pair : IsPairA (EU (n := n) true) (EU false) := by
  refine ⟨EU_gl true, EU_gl false, fun a b c d => ?_⟩
  have h := congrArg (Algebra.lmul ℂ (UE n)) (uL_cm a b c d)
  simp only [map_mul] at h
  exact h
section Lift
variable {V : Type} [AddCommGroup V] [Module ℂ V] {E1 E2 : Fin n → Fin n → Module.End ℂ V}
theorem evalPair_letter_true (E1 E2 : Fin n → Fin n → Module.End ℂ V) (a b : Fin n) :
    GlobalTheory.CompanionTheory.PairMult.ev2 E1 E2 (lt true a b) = E1 a b := by
  simp [GlobalTheory.CompanionTheory.PairMult.ev2]
theorem evalPair_letter_false (E1 E2 : Fin n → Fin n → Module.End ℂ V) (a b : Fin n) :
    GlobalTheory.CompanionTheory.PairMult.ev2 E1 E2 (lt false a b) = E2 a b := by
  simp [GlobalTheory.CompanionTheory.PairMult.ev2]
def rho (h : IsPairA E1 E2) : UE n →ₐ[ℂ] Module.End ℂ V :=
  RingQuot.liftAlgHom ℂ ⟨GlobalTheory.CompanionTheory.PairMult.ev2 E1 E2, by
    intro x y hxy
    cases hxy with
    | gl s a b c d =>
      cases s
      · simp only [map_sub, map_mul, apply_ite (GlobalTheory.CompanionTheory.PairMult.ev2 E1 E2), map_zero, evalPair_letter_false]
        exact h.2.1 a b c d
      · simp only [map_sub, map_mul, apply_ite (GlobalTheory.CompanionTheory.PairMult.ev2 E1 E2), map_zero, evalPair_letter_true]
        exact h.1 a b c d
    | cm a b c d =>
      simp only [map_mul, evalPair_letter_true, evalPair_letter_false]
      exact h.2.2 a b c d⟩
def piV (h : IsPairA E1 E2) (x : V) : UE n →ₗ[ℂ] V where
  toFun t := rho h t x
  map_add' s t := by simp
  map_smul' c t := by simp
end Lift
section RU
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def RU (lev : Fin n → ℕ) (E1 E2 : Fin n → Fin n → Module.End ℂ V) : Submodule ℂ V :=
  Submodule.span ℂ {y | ∃ a b v, lev a < lev b ∧ (y = E1 a b v ∨ y = E2 a b v)}
theorem RU_comm (lev : Fin n → ℕ) (E1 E2 : Fin n → Fin n → Module.End ℂ V) : RU lev E1 E2 = RU lev E2 E1 := by
  simp only [RU, or_comm]
theorem left_mem (lev : Fin n → ℕ) (E1 E2 : Fin n → Fin n → Module.End ℂ V) {a b : Fin n} (h : lev a < lev b) (v : V) :
    E1 a b v ∈ RU lev E1 E2 :=
  Submodule.subset_span ⟨a, b, v, h, Or.inl rfl⟩
theorem right_mem (lev : Fin n → ℕ) (E1 E2 : Fin n → Fin n → Module.End ℂ V) {a b : Fin n} (h : lev a < lev b) (v : V) :
    E2 a b v ∈ RU lev E1 E2 :=
  Submodule.subset_span ⟨a, b, v, h, Or.inr rfl⟩
theorem RU_stab (lev : Fin n → ℕ) {G H : Fin n → Fin n → Module.End ℂ V} (hG : GlRel G)
    (hc : ∀ a b c d, G a b * H c d = H c d * G a b) {p q : Fin n} (hpq : lev p = lev q) :
    RU lev G H ≤ (RU lev G H).comap (G p q) := by
  refine Submodule.span_le.2 ?_
  rintro y ⟨a, b, v, hab, rfl | rfl⟩
  · have h := congrArg (fun T : Module.End ℂ V => T v) (hG p q a b)
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at h
    have h' : G p q (G a b v) = G a b (G p q v) +
        (((if q = a then G p b else 0) - (if b = p then G a q else 0) : Module.End ℂ V) v) := by
      rw [LinearMap.sub_apply, ← h]; abel
    show G p q (G a b v) ∈ RU lev G H
    rw [h']
    refine add_mem (left_mem lev G H hab _) ?_
    rw [LinearMap.sub_apply]
    refine sub_mem ?_ ?_
    · split_ifs with e
      · subst e; exact left_mem lev G H (by omega) _
      · simp
    · split_ifs with e
      · subst e; exact left_mem lev G H (by omega) _
      · simp
  · have h := congrArg (fun T : Module.End ℂ V => T v) (hc p q a b)
    simp only [Module.End.mul_apply] at h
    show G p q (H a b v) ∈ RU lev G H
    rw [h]
    exact right_mem lev G H hab _
end RU
section Quot
variable (lev : Fin n → ℕ)
abbrev WQ : Type := UE n ⧸ RU lev (EU (n := n) true) (EU false)
theorem EU_stab (s : Bool) {p q : Fin n} (hpq : lev p = lev q) :
    RU lev (EU (n := n) true) (EU false) ≤ (RU lev (EU (n := n) true) (EU false)).comap (EU s p q) := by
  cases s
  · rw [RU_comm]
    exact RU_stab lev (EU_gl false) (fun a b c d => (EU_pair.2.2 c d a b).symm) hpq
  · exact RU_stab lev (EU_gl true) EU_pair.2.2 hpq
def XW (s : Bool) (p q : Fin n) : Module.End ℂ (WQ (n := n) lev) :=
  if h : lev p = lev q then Submodule.mapQ _ _ (EU s p q) (EU_stab lev s h) else 0
end Quot
section Letters
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def toE : FA n →ₐ[ℂ] FA n :=
  FreeAlgebra.lift ℂ fun g => if g.1 then lt true g.2.1 g.2.2 - lt false g.2.1 g.2.2
    else lt true g.2.1 g.2.2 + lt false g.2.1 g.2.2
def toK : FA n →ₐ[ℂ] FA n :=
  FreeAlgebra.lift ℂ fun g => if g.1 then (1 / 2 : ℂ) • (lt false g.2.1 g.2.2 + lt true g.2.1 g.2.2)
    else (1 / 2 : ℂ) • (lt false g.2.1 g.2.2 - lt true g.2.1 g.2.2)
def Lm (lev : Fin n → ℕ) (E1 E2 : Fin n → Fin n → Module.End ℂ V) : (Lt n → V) →ₗ[ℂ] V :=
  ∑ l : Lt n, if inUU lev l then (xL E1 E2 l) ∘ₗ LinearMap.proj l else 0
end Letters
end GlobalTheory.CompanionTheory.RealHCLv


