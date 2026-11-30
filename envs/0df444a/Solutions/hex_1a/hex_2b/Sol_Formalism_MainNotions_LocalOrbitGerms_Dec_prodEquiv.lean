-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.Dec.prodEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:26:39.504318+00:00
-- url     : https://prove2.me/submissions/6c3c68fd-a986-4052-a82e-9e0988d95e2a

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Theorems.hex_97.hex_fa.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_mk_of
import Theorems.hex_c0.hex_06.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_mk_zero
import Theorems.hex_3e.hex_a2.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_Tri_ne
import Theorems.hex_8c.hex_34.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_mul_diag
import Theorems.hex_12.hex_de.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_mul_off
import Theorems.hex_8b.hex_47.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_mul_on
import Theorems.hex_41.hex_1f.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_mk_coords
import Theorems.hex_95.hex_ba.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_measurable_entry
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_18.hex_04.Thm_Formalism_FourierDecayAlt_P_A6x8_Near_mul
import Theorems.hex_10.hex_1d.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_mul
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_28.hex_b6.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_mul
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_c5.hex_9e.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_sub
import Theorems.hex_44.hex_c5.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul
import Theorems.hex_ea.hex_4b.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_sub
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open MeasureTheory Matrix Formalism.DoubleCosetMeasures
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalOrbitGerms.Dec
variable {K : Type} [CommRing K] {n : ℕ}
variable {P Q₁ Q₂ : Fin n × Fin n → Prop} [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂]
namespace Formalism.MainNotions.LocalOrbitGerms.Dec
theorem _root_.solution [TopologicalSpace K] [IsTopologicalRing K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (hS : TriangularShearMeasurePreserving) (hM : CoordinateMergeMeasurable) (μ : Measure K)
    [SigmaFinite μ] [μ.IsAddLeftInvariant] (hP : Tri P) (h₁ : ∀ p, Q₁ p → P p)
    (h₂ : ∀ p, Q₂ p → P p) (hor : ∀ p, P p → Q₁ p ∨ Q₂ p) (hd : ∀ p, Q₁ p → ¬ Q₂ p) :
    ∃ a : (({p // Q₁ p} → K) × ({p // Q₂ p} → K)) ≃ᵐ ({p // P p} → K),
      MeasurePreserving a ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
        (Measure.pi fun _ => μ) ∧
      ∀ x y, mk P (a (x, y)) = mk Q₁ x * mk Q₂ y := by
  obtain ⟨m, hm, hmm⟩ := hM {p // Q₁ p} {p // Q₂ p} {p // P p} K μ (splitEquiv h₁ h₂ hor hd)
  let T : ({p // P p} → K) → ({p // P p} → K) :=
    fun z p => (mk Q₁ (res h₁ z) * mk Q₂ (res h₂ z)) p.1.1 p.1.2
  have hT : Measurable T := by
    refine measurable_pi_iff.2 fun p => ?_
    simp only [T, Matrix.mul_apply]
    first
      | exact Finset.measurable_sum _ fun c _ => (measurable_entry h₁ p.1.1 c).mul (measurable_entry h₂ c p.1.2)
      | exact Finset.measurable_sum' _ fun c _ => (measurable_entry h₁ p.1.1 c).mul (measurable_entry h₂ c p.1.2)
      | (apply Finset.measurable_sum
         intro c _
         exact (measurable_entry h₁ p.1.1 c).mul (measurable_entry h₂ c p.1.2))
  have hsum : ∀ (z : {p // P p} → K) (a b : Fin n) (hp : P (a, b)),
      mk Q₁ (res h₁ z) a b + mk Q₂ (res h₂ z) a b = z ⟨(a, b), hp⟩ := by
    intro z a b hp
    have hab : a ≠ b := hP.ne hp
    rcases hor _ hp with hq | hq
    · rw [mk_of Q₁ _ hab hq, mk_zero Q₂ _ hab (hd _ hq), add_zero]
      try rfl
    · rw [mk_zero Q₁ _ hab (fun h => hd _ h hq), mk_of Q₂ _ hab hq, zero_add]
      try rfl
  have hrest : ∀ (z : {p // P p} → K) (a b : Fin n) (hp : P (a, b)),
      T z ⟨(a, b), hp⟩ - z ⟨(a, b), hp⟩ = rest (res h₁ z) (res h₂ z) a b := by
    intro z a b hp
    have hab : a ≠ b := hP.ne hp
    show (mk Q₁ (res h₁ z) * mk Q₂ (res h₂ z)) a b - z ⟨(a, b), hp⟩ = _
    rw [mul_on _ _ hab, ← hsum z a b hp]
    ring
  have hdep : ∀ (i : {p // P p}) (z z' : {p // P p} → K), (∀ j : {p // P p}, rk j.1 < rk i.1 → z j = z' j) →
      T z i - z i = T z' i - z' i := by
    rintro ⟨⟨a, b⟩, hp⟩ z z' h
    rw [hrest z a b hp, hrest z' a b hp]
    unfold rest
    refine Finset.sum_congr rfl fun c hc => ?_
    have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
    have hca : c ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
    by_cases h1 : Q₁ (a, c)
    · by_cases h2 : Q₂ (c, b)
      · rw [mk_of Q₁ _ (Ne.symm hca) h1, mk_of Q₁ _ (Ne.symm hca) h1, mk_of Q₂ _ hcb h2, mk_of Q₂ _ hcb h2]
        have r1 := hP.rk1 a c b (h₁ _ h1) (h₂ _ h2)
        have r2 := hP.rk2 a c b (h₁ _ h1) (h₂ _ h2)
        show z ⟨(a, c), h₁ _ h1⟩ * z ⟨(c, b), h₂ _ h2⟩ = z' ⟨(a, c), h₁ _ h1⟩ * z' ⟨(c, b), h₂ _ h2⟩
        rw [h ⟨(a, c), h₁ _ h1⟩ r1, h ⟨(c, b), h₂ _ h2⟩ r2]
      · rw [mk_zero Q₂ _ hcb h2, mk_zero Q₂ _ hcb h2, mul_zero, mul_zero]
    · rw [mk_zero Q₁ _ (Ne.symm hca) h1, mk_zero Q₁ _ (Ne.symm hca) h1, zero_mul, zero_mul]
  obtain ⟨e, he, hme⟩ := hS {p // P p} K μ (fun p => rk p.1) (fun z => T z - z) (hT.sub measurable_id)
    (fun i z z' h => hdep i z z' h)
  refine ⟨m.trans e, hme.comp hmm, fun x y => ?_⟩
  have hres1 : res h₁ (m (x, y)) = x := by
    funext q
    show m (x, y) ⟨q.1, h₁ _ q.2⟩ = x q
    rw [hm]
    have hs : (splitEquiv h₁ h₂ hor hd).symm ⟨q.1, h₁ _ q.2⟩ = Sum.inl q := by
      first
        | simp [splitEquiv, q.2]
        | (show (if h : Q₁ q.1 then Sum.inl ⟨q.1, h⟩ else Sum.inr ⟨q.1, _⟩) = Sum.inl q
           rw [dif_pos q.2])
    rw [hs]
    try rfl
  have hres2 : res h₂ (m (x, y)) = y := by
    funext q
    show m (x, y) ⟨q.1, h₂ _ q.2⟩ = y q
    rw [hm]
    have hn : ¬ Q₁ q.1 := fun h => hd _ h q.2
    have hs : (splitEquiv h₁ h₂ hor hd).symm ⟨q.1, h₂ _ q.2⟩ = Sum.inr q := by
      first
        | simp [splitEquiv, hn]
        | (show (if h : Q₁ q.1 then Sum.inl ⟨q.1, h⟩ else Sum.inr ⟨q.1, _⟩) = Sum.inr q
           rw [dif_neg hn])
    rw [hs]
    try rfl
  have hx : (m.trans e) (x, y) = T (m (x, y)) := by
    simp only [MeasurableEquiv.trans_apply, he]
    abel
  rw [hx]
  show mk P (fun p => (mk Q₁ (res h₁ (m (x, y))) * mk Q₂ (res h₂ (m (x, y)))) p.1.1 p.1.2) = _
  rw [hres1, hres2]
  exact mk_coords _ (mul_diag hP h₁ h₂ x y) (fun a b hab h => mul_off hP h₁ h₂ x y hab h)
end Formalism.MainNotions.LocalOrbitGerms.Dec
