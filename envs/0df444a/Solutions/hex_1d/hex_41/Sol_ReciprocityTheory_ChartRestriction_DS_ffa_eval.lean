-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ffa_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:01:42.797251+00:00
-- url     : https://prove2.me/submissions/9dd174df-d460-4659-9884-9020561147a2

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_1a.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumInj
import Definitions.hex_29.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumIrr
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Definitions.hex_bb.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_KFacts
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_7f.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaFA
import Theorems.hex_c8.hex_6d.Thm_ReciprocityTheory_ChartRestriction_DS_ffa_inner_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_14.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_umat_ae
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open Finset Matrix MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {F : Matrix (Fin n) (Fin n) ℂ → ℂ} (hF : ContinuousOn F (UJset ε)) {x : L2 ε}
    (hx : (x : Formalism.REAL.UJ ε → ℂ) =ᵐ[Formalism.REAL.muG ε] fun y => F (Formalism.MainNotions.S.umat y))
    (c : S7.KG ε → ℂ) (hc : Continuous c) (h0 : ∫ k, c k • rreg ε (S7.toMK k) x ∂(dk ε) = 0) :
    ∫ k, c k * F (S7.toMK k) ∂(dk ε) = 0 := by
  classical
  have hmem : ∀ (g : Formalism.REAL.UJ ε) (k : S7.KG ε), Formalism.MainNotions.S.umat g * S7.toMK k ∈ UJset ε :=
    fun g k => (g * (@id (Formalism.REAL.UJ ε) k.1)).2
  have hcu : Continuous fun g : Formalism.REAL.UJ ε => Formalism.MainNotions.S.umat g :=
    Units.continuous_val.comp continuous_subtype_val
  have hjoint : Continuous fun p : Formalism.REAL.UJ ε × S7.KG ε =>
      c p.2 * F (Formalism.MainNotions.S.umat p.1 * S7.toMK p.2) :=
    (hc.comp continuous_snd).mul (hF.comp_continuous
      ((hcu.comp continuous_fst).matrix_mul (ffa_cont_toMK.comp continuous_snd)) fun p => hmem p.1 p.2)
  let Φ : Formalism.REAL.UJ ε → ℂ := fun g => ∫ k, c k * F (Formalism.MainNotions.S.umat g * S7.toMK k) ∂(dk ε)
  have hΦc : Continuous Φ := by
    have h := continuous_parametric_integral_of_continuous (μ := dk ε)
      (f := fun (g : Formalism.REAL.UJ ε) (k : S7.KG ε) => c k * F (Formalism.MainNotions.S.umat g * S7.toMK k))
      hjoint isCompact_univ
    simpa only [Measure.restrict_univ] using h
  have hS : ∀ S : Set (Formalism.REAL.UJ ε), IsCompact S → ∫ g in S, Φ g ∂(Formalism.REAL.muG ε) = 0 := by
    intro S hSc
    have hSm : MeasurableSet S := hSc.isClosed.measurableSet
    have hSf : Formalism.REAL.muG ε S ≠ ⊤ := hSc.measure_lt_top.ne
    have h1 : inner ℂ (indicatorConstLp 2 hSm hSf (1 : ℂ) : L2 ε)
        (∫ k, c k • rreg ε (S7.toMK k) x ∂(dk ε)) = 0 := by
      rw [h0, inner_zero_right]
    rw [ffa_inner_int c hc x] at h1
    have h2 : ∀ k : S7.KG ε, inner ℂ (indicatorConstLp 2 hSm hSf (1 : ℂ) : L2 ε) (rreg ε (S7.toMK k) x) =
        ∫ g in S, F (Formalism.MainNotions.S.umat g * S7.toMK k) ∂(Formalism.REAL.muG ε) := by
      intro k
      obtain ⟨y, hy⟩ : ∃ y : Formalism.REAL.UJ ε, S7.toMK k = Formalism.MainNotions.S.umat y := ⟨k.1, rfl⟩
      rw [hy, L2.inner_indicatorConstLp_one]
      refine setIntegral_congr_ae hSm ?_
      have e1 := rreg_umat_ae ε y x
      have e2 := (quasiMeasurePreserving_mul_right (Formalism.REAL.muG ε) y).ae_eq hx
      filter_upwards [e1, e2] with g hg1 hg2 _
      rw [hg1]
      simp only [Function.comp_apply] at hg2
      rw [hg2]
      rfl
    have h1' : ∫ k, c k * ∫ g in S, F (Formalism.MainNotions.S.umat g * S7.toMK k) ∂(Formalism.REAL.muG ε) ∂(dk ε) = 0 := by
      refine (integral_congr_ae (ae_of_all _ fun k => ?_)).trans h1
      show c k * _ = c k * _
      rw [h2 k]
    have hint : Integrable (Function.uncurry fun (g : Formalism.REAL.UJ ε) (k : S7.KG ε) =>
        c k * F (Formalism.MainNotions.S.umat g * S7.toMK k)) (((Formalism.REAL.muG ε).restrict S).prod (dk ε)) := by
      have hc2 : IsCompact (S ×ˢ (Set.univ : Set (S7.KG ε))) := hSc.prod isCompact_univ
      have h3 := hjoint.continuousOn.integrableOn_compact (μ := (Formalism.REAL.muG ε).prod (dk ε)) hc2
      rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h3
      exact h3
    show ∫ g in S, (∫ k, c k * F (Formalism.MainNotions.S.umat g * S7.toMK k) ∂(dk ε)) ∂(Formalism.REAL.muG ε) = 0
    rw [integral_integral_swap hint]
    first
    | (simp_rw [integral_const_mul]; exact h1')
    | (simp_rw [integral_mul_left]; exact h1')
  have hae : Φ =ᵐ[Formalism.REAL.muG ε] 0 := by
    first
    | exact ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero hΦc.locallyIntegrable hS
    | exact ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' hΦc.locallyIntegrable hS
  have hzero : Φ = 0 := (hΦc.ae_eq_iff_eq (μ := Formalism.REAL.muG ε) continuous_const).1 hae
  have h1 : Φ 1 = 0 := congrFun hzero 1
  have h2 : ∀ k : S7.KG ε, Formalism.MainNotions.S.umat (1 : Formalism.REAL.UJ ε) * S7.toMK k = S7.toMK k := fun k => by
    show (1 : Matrix (Fin n) (Fin n) ℂ) * S7.toMK k = S7.toMK k
    exact Matrix.one_mul _
  simpa only [Φ, h2] using h1
end ReciprocityTheory.ChartRestriction.DS
