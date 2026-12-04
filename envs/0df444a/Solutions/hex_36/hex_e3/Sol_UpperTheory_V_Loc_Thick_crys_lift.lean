-- Prove2me | solution 1 for UpperTheory.V.Loc.Thick.crys_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:07:24.660492+00:00
-- url     : https://prove2.me/submissions/74cf1dff-59c9-4baa-8d0d-0fc28e806631

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_7e.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformAlg
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_35.hex_af.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RestrictCrystallineDeRhamFiniteExt
import Definitions.hex_fe.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TypeDeformPer
import Theorems.hex_77.hex_f4.Thm_UpperTheory_V_Loc_Thick_mem_Dcr
import Theorems.hex_b1.hex_bc.Thm_UpperTheory_V_Loc_Thick_actC_mul
import Theorems.hex_54.hex_1c.Thm_UpperTheory_V_Loc_Thick_actC_one
import Theorems.hex_92.hex_62.Thm_UpperTheory_V_Loc_Thick_mem_Dcr_iff
import Theorems.hex_ee.hex_8c.Thm_UpperTheory_V_Loc_Thick_actC_smulC
import Theorems.hex_32.hex_39.Thm_UpperTheory_V_Loc_Thick_smulC_mem
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_8d.Thm_GlobalTheory_BKRightExact_lift_periods
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_8f.hex_ba.Thm_GlobalTheory_DRFil_Adapted_tensor
import Theorems.hex_e2.hex_31.Thm_GlobalTheory_DRFil_Spans_tensor
import Theorems.hex_95.hex_61.Thm_GlobalTheory_DRFil_TensInj_tensor
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_b6.hex_c3.Thm_GlobalTheory_DRFil_sm_mul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_2b.hex_c0.Thm_GlobalTheory_ExpImage_Lifts_add
import Theorems.hex_4f.hex_4e.Thm_GlobalTheory_ExpImage_Lifts_unique
import Theorems.hex_67.hex_cd.Thm_GlobalTheory_ExpImage_Solv_add
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_b2.hex_a4.Thm_GlobalTheory_FundCont_LatCont_add
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_2d.hex_f1.Thm_GlobalTheory_MemLoc_CrisUnique_unique
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_10.hex_c3.Thm_UpperTheory_V_Loc_Thick_Red_comm
import Theorems.hex_08.hex_cf.Thm_UpperTheory_V_Loc_Thick_Red_pi
import Theorems.hex_56.hex_6e.Thm_UpperTheory_V_Loc_Thick_Red_tensor
import Theorems.hex_af.hex_42.Thm_UpperTheory_V_Loc_Thick_lift_param
import Theorems.hex_b6.hex_47.Thm_UpperTheory_V_Loc_Thick_rTensor_act
import Theorems.hex_e6.hex_37.Thm_UpperTheory_V_Loc_Thick_rTensor_sm
import Theorems.hex_76.hex_76.Thm_UpperTheory_V_Loc_Thick_red_self
import Theorems.hex_84.hex_dc.Thm_UpperTheory_V_Loc_Thick_sm_one
import Theorems.hex_80.hex_5a.Thm_UpperTheory_V_Loc_Thick_trace_eq
import Theorems.hex_7c.hex_98.Thm_UpperTheory_V_Loc_tiedP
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct Module UpperTheory.V.Loc
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.Thick
variable {l : ℕ} [Fact l.Prime]
variable {E B V V' : Type} [Field E] [CommRing B] [Algebra ℚ_[l] E] [Algebra ℚ_[l] B] [Algebra E B]
  [IsScalarTower ℚ_[l] E B] [Module.Finite E B] {π : B →ₐ[E] E} (hπ : ∀ a, π a = 0 → IsNilpotent a)
  [AddCommGroup V] [Module B V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] B V] [FiniteDimensional ℚ_[l] V]
  [AddCommGroup V'] [Module E V'] [Module ℚ_[l] V'] [IsScalarTower ℚ_[l] E V'] [FiniteDimensional ℚ_[l] V']
  {p : V →ₗ[ℚ_[l]] V'} {Λ : (B →ₗ[E] E) → V →ₗ[ℚ_[l]] V'} (hV : Red π p Λ)
  {K : FinExt l} (ρ : Representation B ↥(GK K) V) (ρ' : Representation E ↥(GK K) V')
  (hρ : ∀ g x, p (ρ g x) = ρ' g (p x))
include hπ hV hρ
namespace UpperTheory.V.Loc.Thick
theorem _root_.solution {L : FinExt l} (h : K.1 ≤ L.1) (hc : Crys L (ρ.comp (incl h) : Representation B ↥(GK L) V))
    {n : ℕ} {t : ↥(GK K) → E} (ht : CrysTypeOver K L h ρ' n t) :
    CrysTypeOver K L h ρ n fun γ => algebraMap E B (t γ) := by
  obtain ⟨T⟩ := tiedP l
  obtain ⟨hn, -, x', hx', hb, htr⟩ := ht
  have hs : ∀ y ∈ Dcr (GK L).subtype (ρ'.comp (incl h) : Representation E ↥(GK L) V'),
      ∃ x ∈ Dcr (GK L).subtype (ρ.comp (incl h) : Representation B ↥(GK L) V), p.rTensor (Bcr l) x = y := by
    intro y hy
    obtain ⟨x, hx, e⟩ := (GlobalTheory.BKRightExact.lift_periods T L ℚ_[l]
      (resCoef ℚ_[l] (ρ.comp (incl h) : Representation B ↥(GK L) V))
      (resCoef ℚ_[l] (ρ'.comp (incl h) : Representation E ↥(GK L) V')) p (fun g => hρ _) hV.surj hc).2.1 y
      ((mem_Dcr_iff L _ y).1 hy)
    exact ⟨x, (mem_Dcr_iff L _ x).2 hx, e⟩
  choose x hx e using fun a => hs _ (hx' a)
  have hp : ∀ c : Fin n → B ⊗[ℚ_[l]] ↥(K0 L), p.rTensor (Bcr l) (∑ a, smulC V L (c a) (x a)) =
      ∑ a, smulC V' L ((π.toLinearMap.restrictScalars ℚ_[l]).rTensor _ (c a)) (x' a) := by
    intro c
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← e]
    exact rTensor_sm (π.toLinearMap.restrictScalars ℚ_[l]) p hV.smul _ _
  have hB : ∀ y ∈ Dcr (GK L).subtype (ρ.comp (incl h) : Representation B ↥(GK L) V),
      ∃! c : Fin n → B ⊗[ℚ_[l]] ↥(K0 L), y = ∑ a, smulC V L (c a) (x a) := by
    have := lift_param hπ (hV.tensor (Bcr l)) (((red_self ℚ_[l] π).tensor ↥(K0 L)).pi (Fin n))
      (par ↥(K0 L) x) (par ↥(K0 L) x') hp
      (Dcr (GK L).subtype (ρ.comp (incl h) : Representation B ↥(GK L) V)) ⊥
      (Dcr (GK L).subtype (ρ'.comp (incl h) : Representation E ↥(GK L) V')) ⊥ bot_le
      (fun c => show ∑ a, smulC V L (c a) (x a) ∈ _ from Submodule.sum_mem _ fun a _ => smulC_mem L _ _ (hx a))
      (fun y hy => ⟨0, Submodule.zero_mem _, by rw [map_zero, (Submodule.mem_bot E).1 hy]⟩)
      (fun f J hf y hy => ⟨fun hy' => (mem_Dcr _ _ _).2 fun g => ?_, fun hy' => ?_⟩)
      (by simp only [Submodule.mem_bot, sub_eq_zero]; exact hb)
    · simp only [Submodule.mem_bot, sub_eq_zero] at this
      exact this
    · rw [← (hV.tensor (Bcr l)).comm (actC (GK L).subtype (ρ.comp (incl h) : Representation B ↥(GK L) V) g)
        (actC (GK L).subtype (ρ'.comp (incl h) : Representation E ↥(GK L) V') g)
        (rTensor_act p _ _ (hρ _) _) hf hy, (mem_Dcr _ _ _).1 hy']
    · rw [(Submodule.mem_bot B).1 hy', map_zero]; exact Submodule.zero_mem _
  refine ⟨hn, hc, x, hx, hB, fun γ hγ M hM => ?_⟩
  let q : B ⊗[ℚ_[l]] ↥(K0 L) →ₐ[ℚ_[l]] E ⊗[ℚ_[l]] ↥(K0 L) :=
    Algebra.TensorProduct.map (π.restrictScalars ℚ_[l]) (AlgHom.id _ _)
  let s : E ⊗[ℚ_[l]] ↥(K0 L) →ₐ[ℚ_[l]] B ⊗[ℚ_[l]] ↥(K0 L) :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom ℚ_[l] E B) (AlgHom.id _ _)
  have hq : ∀ c, (π.toLinearMap.restrictScalars ℚ_[l]).rTensor _ c = q c := fun c => rfl
  have hqs : ∀ c, q (s c) = c := by
    intro c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a k => simp [q, s]
  have hnil : ∀ c, q c = 0 → IsNilpotent c := by
    intro c hc
    refine Submodule.smul_induction_on (p := fun c => IsNilpotent c)
      (((red_self ℚ_[l] π).tensor ↥(K0 L)).ker c hc) (fun j hj w _ => ?_) fun a b ha hb =>
        (Commute.all _ _).isNilpotent_add ha hb
    rw [Algebra.smul_def]
    exact (Commute.all _ _).isNilpotent_mul_right ((hπ j hj).map _)
  have h1 : (q.toRingHom.mapMatrix M).trace = t γ ⊗ₜ[ℚ_[l]] (1 : ↥(K0 L)) := by
    refine htr γ hγ _ fun b => ?_
    have := congrArg (p.rTensor (Bcr l)) (hM b)
    rw [hp, actC, rTensor_act p _ _ (hρ γ), e] at this
    exact this
  have h2 : ∀ (k : ℕ) b, actC (GK K).subtype ρ (γ ^ k) (x b) = ∑ a, smulC V L ((M ^ k) a b) (x a) := by
    intro k
    induction k with
    | zero =>
      intro b
      rw [pow_zero, pow_zero, actC_one, Finset.sum_eq_single b]
      · rw [Matrix.one_apply_eq]; exact (sm_one _).symm
      · intro a _ ha
        rw [Matrix.one_apply_ne ha, map_zero, LinearMap.zero_apply]
      · simp
    | succ k ih =>
      intro b
      rw [pow_succ', actC_mul, ih, map_sum, pow_succ']
      simp only [actC_smulC (GK K).subtype ρ L γ (Or.inr hγ), hM, map_sum, Matrix.mul_apply, LinearMap.sum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      rw [mul_comm]
      exact (sm_mul _ _ _).symm
  have hN : ((GK L).subgroupOf (GK K)).index ≠ 0 := by
    haveI := L.2
    have h3 : (GK L).index ≠ 0 := by
      rw [GK, ← IntermediateField.finrank_eq_fixingSubgroup_index]
      exact Module.finrank_pos.ne'
    exact fun h0 => h3 (Subgroup.index_eq_zero_of_relIndex_eq_zero h0)
  have h3 : M ^ ((GK L).subgroupOf (GK K)).index = 1 := by
    ext1 a b
    have h4 := h2 0 b
    rw [pow_zero, pow_zero, actC_one] at h4
    have h5 := (mem_Dcr _ _ _).1 (hx b) ⟨_, Subgroup.pow_index_mem ((GK L).subgroupOf (GK K)) γ⟩
    exact congrFun ((hB _ (hx b)).unique (h5.symm.trans (h2 _ b)) h4) a
  have h4 := trace_eq q.toRingHom hnil ((GK L).subgroupOf (GK K)).index
    (by simpa using (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hN : (_ : ℚ_[l]) ≠ 0)).map
          (algebraMap ℚ_[l] (B ⊗[ℚ_[l]] ↥(K0 L))))
    M (s.toRingHom.mapMatrix (q.toRingHom.mapMatrix M)) h3
    (by rw [← map_pow, ← map_pow, h3, map_one, map_one]) (by ext1 a b; exact (hqs _).symm)
  rw [h4]
  refine (AddMonoidHom.map_trace s.toRingHom _).symm.trans ?_
  rw [h1]
  simp [s]
end UpperTheory.V.Loc.Thick
