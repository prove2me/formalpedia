-- Prove2me | solution 1 for GlobalTheory.ResSel.AltSpan.spanTwo_of_galHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:09.211773+00:00
-- url     : https://prove2.me/submissions/62428096-f0f0-48bf-9cee-9ffda65cd4b6

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_cc.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameInertiaElementActsByScalar
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanTwoOfGaloisHypothesis
import Theorems.hex_b4.hex_27.Thm_GlobalTheory_ResSel_AltSpan_symm_of_forms
import Theorems.hex_19.hex_e9.Thm_GlobalTheory_ResSel_AltSpan_red_apply
import Theorems.hex_49.hex_e5.Thm_GlobalTheory_ResSel_AltSpan_eps_cj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ed.hex_4e.Thm_Formalism_MainNotions_BlochKatoReduction_Gen_Tgl_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c2.hex_ff.Thm_GlobalTheory_TwSys_TameScalar_exists_scalar_tmat_of_tame_inertia
import Theorems.hex_c6.hex_9e.Thm_GlobalTheory_TwistDet_cConj_apply
import Theorems.hex_70.hex_64.Thm_GlobalTheory_TwistDet_cConj_cConj
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_f3.hex_25.Thm_UpperTheory_KStar_r_odd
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
open Matrix
open GlobalTheory GlobalTheory.ResSel GlobalTheory.ResSel.AltSpan
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun
  GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
namespace GlobalTheory.ResSel.AltSpan
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N)
    (bkP : BKPh X) (i : X.Tw) (s : X.Sig i), GalHyp bkP i s → SpanTwo i s := by
  intro D N X bkP i s hG K _ _ _ _ hK ρ hρ z hz L hL A hA hAT n x y hx hy c hc a b
  obtain ⟨d, hd, hd2, -, hεz⟩ := GlobalTheory.TwSys.TameScalar.exists_scalar_tmat_of_tame_inertia D N X bkP i s z hG.1 hz
  let φ : IsLocalRing.ResidueField (X.O0 i) →+* K :=
    Ideal.Quotient.lift (IsLocalRing.maximalIdeal (X.O0 i)) (algebraMap (X.O0 i) K) hK
  have hφ : ∀ t, φ (IsLocalRing.residue (X.O0 i) t) = algebraMap (X.O0 i) K t := fun t => rfl
  let T : GE N →* Matrix (Fin D.R.r) (Fin D.R.r) K :=
    (algebraMap (X.O0 i) K).mapMatrix.toMonoidHom.comp ((Units.coeHom _).comp (Tgl i s))
  have hT : ∀ g, T g = (Tmat i s g).map (algebraMap (X.O0 i) K) := fun g => by rw [← Tgl_coe]; rfl
  have hred : ∀ g v, red i K (Tgl i s) g v = T g *ᵥ v := fun g v => red_apply i K _ g v
  have hcj : ∀ g, IsCj X g (cConj X g) := fun g => cConj_apply X g
  let ε : GE N → K := fun g => algebraMap (X.O0 i) K ((eps0 X i g : (X.O0 i)ˣ) : X.O0 i)
  have hεc : ∀ g, ε (cConj X g) = ε g := fun g => by simp only [ε, eps_cj]
  have hspan : Submodule.span K (Set.range T) = ⊤ := by
    have hB : ∀ B : Matrix (Fin D.R.r) (Fin D.R.r) (IsLocalRing.ResidueField (X.O0 i)),
        B.map φ ∈ Submodule.span K (Set.range T) := fun B => by
      have hM : B ∈ Submodule.span _ (Set.range (rbar X i s)) := hG.2.1.1 ▸ Submodule.mem_top
      induction hM using Submodule.span_induction with
      | mem B hB =>
        obtain ⟨g, rfl⟩ := hB
        have : (rbar X i s g).map φ = algebraMap (X.O0 i) K ((chiS i s g : (X.O0 i)ˣ) : X.O0 i) • T g := by
          ext p q
          simp only [hT, rbar, Tmat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, hφ, ← map_mul, Units.mul_inv_cancel_left]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
      | zero => rw [Matrix.map_zero _ (map_zero φ)]; exact Submodule.zero_mem _
      | add B B' _ _ h h' => rw [Matrix.map_add _ (map_add φ)]; exact Submodule.add_mem _ h h'
      | smul t B _ h =>
        have : (t • B).map φ = φ t • B.map φ := by ext p q; simp
        rw [this]
        exact Submodule.smul_mem _ _ h
    rw [eq_top_iff]
    intro M _
    rw [matrix_eq_sum_single M]
    refine Submodule.sum_mem _ fun p _ => Submodule.sum_mem _ fun q _ => ?_
    have : single p q (M p q) = M p q • (single p q (1 : IsLocalRing.ResidueField (X.O0 i))).map φ := by
      rw [Matrix.map_single, map_one, smul_single, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (hB _)
  have hinv : ∀ g, (T (cConj X g))ᵀ * A * T g = ε g • A := fun g => by
    have e : (T (cConj X g))ᵀ * (Tdual i s (cConj X g)).map (algebraMap (X.O0 i) K) =
        ε g • (1 : Matrix (Fin D.R.r) (Fin D.R.r) K) := by
      have hu : IsUnit (Tmat i s (cConj X g)).det := by
        rw [← Tgl_coe, ← isUnit_iff_isUnit_det]
        exact Units.isUnit _
      have e1 : (Tdual i s (cConj X g)).map (algebraMap (X.O0 i) K) =
          ε g • ((Tmat i s (cConj X g))⁻¹ᵀ).map (algebraMap (X.O0 i) K) := by
        ext p q
        simp only [Tdual, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, eps_cj, ε]
      rw [e1, Matrix.mul_smul, hT, ← transpose_map, ← Matrix.map_mul, ← transpose_mul, nonsing_inv_mul _ hu, transpose_one,
        Matrix.map_one _ (map_zero _) (map_one _)]
    rw [mul_assoc, hT g, ← hAT g _ (hcj g), ← mul_assoc, e, Matrix.smul_mul, one_mul]
  refine symm_of_forms T (UpperTheory.KStar.r_odd D.R) ε hspan (cConj X) (cConj_cConj X) hεc A hA hinv L hL.2.1
    (fun h hh => (hL.2.2.1 h _ (hcj h)).mp hh) (fun h hh => ?_) z (algebraMap (X.O0 i) K d) ?_ (by simp [ε, hεz]) ?_ hL.2.2.2.1
    (fun a => (x a).1) (fun a g h => by rw [(x a).2.2, hred]) (fun e he => ?_) c (fun h hh => ?_) a b
  · have := congrArg (fun M => M.map φ) (hL.2.2.2.2 h hh).1
    simp only [Matrix.map_map] at this
    rw [Matrix.map_one _ (map_zero φ) (map_one φ)] at this
    rw [hT, ← this]
    rfl
  · simpa using (hd2.map (algebraMap (X.O0 i) K)).ne_zero
  · rw [hT, hd]
    ext p q
    by_cases hpq : p = q <;> simp [hpq]
  · funext a
    refine Fintype.linearIndependent_iff.mp hx e ?_ a
    obtain ⟨m, hm⟩ := he
    have : ∑ a, e a • cl (x a) = cl (∑ a, e a • x a) := by
      simp only [cl, ← Submodule.mkQ_apply, map_sum, map_smul]
    rw [this, cl, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, mem_coboundaries1]
    refine ⟨m, fun g => ?_⟩
    rw [hred, ← hm]
    simp [Finset.sum_apply]
  · rw [← hc h hh _ (hcj h)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have e1 := hy b _ _ (hcj (cConj X h))
    rw [cConj_cConj] at e1
    rw [form, e1, hy b _ _ (hcj h)]
end GlobalTheory.ResSel.AltSpan
