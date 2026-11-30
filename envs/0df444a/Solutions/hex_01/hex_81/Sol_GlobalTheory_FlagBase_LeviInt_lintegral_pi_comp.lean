-- Prove2me | solution 1 for GlobalTheory.FlagBase.LeviInt.lintegral_pi_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:56:18.818258+00:00
-- url     : https://prove2.me/submissions/351a17c0-bc46-49ea-ab0c-3f856dc72a00

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_cb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRpowNegChangeOfVariable
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_19.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLeviRealPlacesProductMeasureStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_75.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorIntegralModIntegralPointsLe
import Theorems.hex_d3.hex_5c.Thm_GlobalTheory_FlagBase_LeviInt_lintegral_pi_succ
import Theorems.hex_65.hex_19.Thm_GlobalTheory_FlagBase_LeviInt_measurable_insertNth
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.LeviInt
namespace GlobalTheory.FlagBase.LeviInt
theorem _root_.solution (ρ : Measure ℝ) [SigmaFinite ρ] : ∀ (a : ℕ) (X : Fin a → Type)
    [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)] (p : ∀ i, X i → ℝ)
    (w : Fin a → ℝ → ENNReal) (s : Fin a → ENNReal), (∀ i, Measurable (p i)) → (∀ i, Measurable (w i)) →
    (∀ i (G : ℝ → ENNReal), Measurable G → ∫⁻ x, G (p i x) ∂ν i = s i * ∫⁻ t, G t * w i t ∂ρ) →
    ∀ F : (Fin a → ℝ) → ENNReal, Measurable F → ∫⁻ z, F (fun i => p i (z i)) ∂Measure.pi ν =
      (∏ i, s i) * ∫⁻ τ, F τ * ∏ i, w i (τ i) ∂Measure.pi fun _ => ρ := by
  intro a
  induction a with
  | zero =>
    intro X _ ν _ p w s hp hw hs F hF
    rw [lintegral_unique, lintegral_unique, Measure.pi_univ, Measure.pi_univ]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, mul_one]
    all_goals exact congrArg F (Subsingleton.elim _ _)
  | succ a ih =>
    intro X _ ν _ p w s hp hw hs F hF
    have hprod : Measurable fun τ : Fin a → ℝ => ∏ i, w (Fin.succAbove 0 i) (τ i) :=
      Finset.measurable_prod _ fun i _ => (hw _).comp (measurable_pi_apply i)
    have hK : Measurable fun q : ℝ × (Fin a → ℝ) =>
        F (Fin.insertNth 0 q.1 q.2) * ∏ i, w (Fin.succAbove 0 i) (q.2 i) :=
      (hF.comp (measurable_insertNth (X := fun _ => ℝ))).mul (hprod.comp measurable_snd)
    have hKt : ∀ t : ℝ, Measurable fun τ : Fin a → ℝ =>
        F (Fin.insertNth 0 t τ) * ∏ i, w (Fin.succAbove 0 i) (τ i) := by
      intro t
      have hc : Measurable fun τ : Fin a → ℝ => ((t, τ) : ℝ × (Fin a → ℝ)) :=
        by fun_prop
      exact hK.comp hc
    obtain ⟨H, hHdef⟩ : ∃ H : ℝ → ENNReal, ∀ t, H t = ∫⁻ τ, F (Fin.insertNth 0 t τ) *
        ∏ i, w (Fin.succAbove 0 i) (τ i) ∂Measure.pi (fun _ : Fin a => ρ) := ⟨_, fun t => rfl⟩
    have hH : Measurable H := by
      have hHf : H = fun t => ∫⁻ τ, F (Fin.insertNth 0 t τ) *
          ∏ i, w (Fin.succAbove 0 i) (τ i) ∂Measure.pi (fun _ : Fin a => ρ) := funext hHdef
      rw [hHf]
      exact hK.lintegral_prod_right'
    have hinner : ∀ x : X 0, ∫⁻ y, F (fun i => p i (Fin.insertNth 0 x y i))
        ∂Measure.pi (fun i => ν (Fin.succAbove 0 i)) = (∏ i, s (Fin.succAbove 0 i)) * H (p 0 x) := by
      intro x
      have hfun : ∀ y : (∀ i, X (Fin.succAbove 0 i)), (fun i => p i (Fin.insertNth 0 x y i)) =
          Fin.insertNth (α := fun _ => ℝ) 0 (p 0 x) (fun i => p (Fin.succAbove 0 i) (y i)) := by
        intro y
        clear ih hs hw hprod hK hKt hHdef hH
        symm
        rw [Fin.insertNth_eq_iff]
        constructor
        · simp only [Fin.insertNth_apply_same]
        · funext k
          show p (Fin.succAbove 0 k) (y k) = p (Fin.succAbove 0 k) (Fin.insertNth 0 x y (Fin.succAbove 0 k))
          rw [Fin.insertNth_apply_succAbove]
      have hFx : Measurable fun τ : Fin a → ℝ => F (Fin.insertNth 0 (p 0 x) τ) := by
        have hc : Measurable fun τ : Fin a → ℝ => ((p 0 x, τ) : ℝ × (Fin a → ℝ)) :=
          by fun_prop
        exact (hF.comp (measurable_insertNth (X := fun _ => ℝ))).comp hc
      refine (lintegral_congr fun y => congrArg F (hfun y)).trans ?_
      rw [hHdef]
      exact ih (fun i => X (Fin.succAbove 0 i)) (fun i => ν (Fin.succAbove 0 i))
        (fun i => p (Fin.succAbove 0 i)) (fun i => w (Fin.succAbove 0 i)) (fun i => s (Fin.succAbove 0 i))
        (fun i => hp _) (fun i => hw _) (fun i => hs _) (fun τ => F (Fin.insertNth 0 (p 0 x) τ)) hFx
    have hR : ∀ t, ∫⁻ τ, F (Fin.insertNth 0 t τ) * ∏ i, w i (Fin.insertNth (α := fun _ => ℝ) 0 t τ i)
        ∂Measure.pi (fun _ : Fin a => ρ) = w 0 t * H t := by
      intro t
      rw [hHdef]
      calc _ = ∫⁻ τ, w 0 t * (F (Fin.insertNth 0 t τ) * ∏ i, w (Fin.succAbove 0 i) (τ i))
              ∂Measure.pi (fun _ : Fin a => ρ) := by
            refine lintegral_congr fun τ => ?_
            rw [Fin.prod_univ_succAbove _ 0]
            simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
            ring
        _ = _ := lintegral_const_mul _ (hKt t)
    have hmL : Measurable fun z : (∀ i, X i) => F (fun i => p i (z i)) :=
      hF.comp (measurable_pi_lambda _ fun i => (hp i).comp (measurable_pi_apply i))
    have hmR : Measurable fun τ : Fin (a + 1) → ℝ => F τ * ∏ i, w i (τ i) :=
      hF.mul (Finset.measurable_prod _ fun i _ => (hw i).comp (measurable_pi_apply i))
    calc ∫⁻ z, F (fun i => p i (z i)) ∂Measure.pi ν
        = ∫⁻ x, ∫⁻ y, F (fun i => p i (Fin.insertNth 0 x y i))
            ∂Measure.pi (fun i => ν (Fin.succAbove 0 i)) ∂ν 0 := lintegral_pi_succ ν _ hmL
      _ = ∫⁻ x, (∏ i, s (Fin.succAbove 0 i)) * H (p 0 x) ∂ν 0 := lintegral_congr fun x => hinner x
      _ = (∏ i, s (Fin.succAbove 0 i)) * (s 0 * ∫⁻ t, H t * w 0 t ∂ρ) := by
          have hHp : Measurable fun x => H (p 0 x) := hH.comp (hp 0)
          rw [lintegral_const_mul _ hHp]
          rw [show ∫⁻ x, H (p 0 x) ∂ν 0 = _ from hs 0 H hH]
      _ = (∏ i, s i) * ∫⁻ t, w 0 t * H t ∂ρ := by
          rw [Fin.prod_univ_succAbove s 0]
          simp_rw [mul_comm (H _) (w 0 _)]
          ring
      _ = (∏ i, s i) * ∫⁻ t, ∫⁻ τ, F (Fin.insertNth 0 t τ) *
            ∏ i, w i (Fin.insertNth (α := fun _ => ℝ) 0 t τ i) ∂Measure.pi (fun _ : Fin a => ρ) ∂ρ := by
          congr 1
          exact lintegral_congr fun t => (hR t).symm
      _ = (∏ i, s i) * ∫⁻ τ, F τ * ∏ i, w i (τ i) ∂Measure.pi fun _ => ρ := by
          congr 1
          exact (lintegral_pi_succ (fun _ => ρ) _ hmR).symm
end GlobalTheory.FlagBase.LeviInt
