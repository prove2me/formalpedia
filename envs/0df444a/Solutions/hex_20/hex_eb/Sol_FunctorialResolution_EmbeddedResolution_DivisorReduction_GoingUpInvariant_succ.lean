-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.DivisorReduction.GoingUpInvariant.succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:38:47.266571+00:00
-- url     : https://prove2.me/submissions/9e0b9ed9-6b1d-4216-b642-d6655147764e

import Mathlib
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_62.hex_27.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupSmoothness
import Definitions.hex_e9.hex_50.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsBlowup
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_7b.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_DerivativeIdealSheaf
import Definitions.hex_e5.hex_66.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_LogDerivativeIdealSheaf
import Definitions.hex_7f.hex_b3.Def_Development_ResolutionOfSingularities_Foundations_Schemes_SchemeMorphismProperties
import Definitions.hex_bb.hex_8a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactIdeal
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_d3.hex_d0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_StrictTransformRestriction
import Definitions.hex_36.hex_2f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_ControlledTransformRestriction
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_94.hex_d5.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_AmbientBlowupSequence
import Definitions.hex_a3.hex_f6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_ControlledTransformBasic
import Definitions.hex_5a.hex_e4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_LogDerivIdealEstimate
import Definitions.hex_cb.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_GoingUpInvariant
import Definitions.hex_38.hex_d9.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_AmbientEmbedding
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_48.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IrreducibleComponentsAlongSequence
import Definitions.hex_e5.hex_41.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_ControlledTransform
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_eb.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequenceBoundary
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_3a.hex_f3.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceTransforms
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_c6.hex_05.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_GoingUpInvariantSucc
import Theorems.hex_5b.hex_f4.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_structureMorphism_ambientBlowupSeq_succ
import Theorems.hex_55.hex_1c.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_ker_embeddingIntoAmbient_succ
import Theorems.hex_98.hex_e1.Thm_FunctorialResolution_Blowup_comap_map_of_isClosedImmersion
import Theorems.hex_3f.hex_92.Thm_FunctorialResolution_EmbeddedResolution_BlowupSequenceData_boundary_length
import Theorems.hex_fa.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_GoingUpInvariant_ambientDerivIdeal_le_center_pow
import Theorems.hex_78.hex_c9.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_GoingUpInvariant_exists_pow_mul_eq_comap_ambientDerivIdeal
import Theorems.hex_51.hex_9e.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_GoingUpInvariant_hasStrictNormalCrossingsWith_center_boundary
import Theorems.hex_c6.hex_a5.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_GoingUpInvariant_hasStrictNormalCrossingsWith_center_ker_cons
import Theorems.hex_f1.hex_53.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_ambientBlowupSeq_center_eq_imageIdealSheaf
import Theorems.hex_21.hex_68.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_ambientBlowupSeq_length
import Theorems.hex_49.hex_80.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_ambientDerivIdeal_order_zero_eq_controlledTransform
import Theorems.hex_e3.hex_53.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_embeddingIntoAmbient_comp_blowupMorphism
import Theorems.hex_22.hex_07.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_isNoetherian_ambientBlowupSeq_schemeAt
import Theorems.hex_ca.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_DivisorReduction_ker_embeddingIntoAmbient_le_center
import Theorems.hex_0f.hex_2c.Thm_FunctorialResolution_EmbeddedResolution_IdealBlowupSequence_isNoetherian_schemeAt
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
import Theorems.hex_9f.hex_d9.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_congr
import Theorems.hex_1a.hex_28.Thm_FunctorialResolution_EmbeddedResolution_derivIdealSheafIterate_le_biSup_logDerivIdealSheafIterate_of_blowup
import Theorems.hex_52.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_effectiveCartierSupportContainsNoComponent
import Theorems.hex_67.hex_66.Thm_FunctorialResolution_EmbeddedResolution_inStrictNormalCrossingPosition_strictTransform_append
import Theorems.hex_1c.hex_a9.Thm_FunctorialResolution_EmbeddedResolution_logDerivIdealSheafIterate_congr
import Theorems.hex_2e.hex_21.Thm_FunctorialResolution_EmbeddedResolution_map_comap_strictTransform_append_exceptionalIdeal
import Theorems.hex_03.hex_86.Thm_FunctorialResolution_EmbeddedResolution_smooth_comp_of_isBlowupAlongIdealSheaf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.DivisorReduction
open FunctorialResolution.EmbeddedResolution.DivisorReduction.GoingUpInvariant
namespace FunctorialResolution.EmbeddedResolution.DivisorReduction.GoingUpInvariant
theorem _root_.solution {hres : FunctorialResolution.Blowup.StrictTransformIsBlowupOfClosedSubscheme.{u}}
    {hno : BlowupPreservesNoetherian.{u}} {T : MarkedIdealWithBoundary.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.structMap]
    [AlgebraicGeometry.LocallyOfFiniteType T.structMap] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (restrictToBoundaryDivisor T j hj I₀ E₀).SequenceOfBlowups}
    {hpr : (MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.CentersContainNoComponent} {t : ℕ}
    (hgoingUp : GoingUpInvariant hres hno T j hj I₀ E₀ s hpr t)
    (hbal : IsDerivBalanced T.base T.structMap I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (restrictToBoundaryDivisor T j hj I₀ E₀).IsAdmissible) (hlift : StrictNormalCrossingsLiftFromDivisor.{u})
    (ht : t < s.length) :
    GoingUpInvariant hres hno T j hj I₀ E₀ s hpr (t + 1) := by
  have hlen : (ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).length = s.length :=
    ambientBlowupSeq_length hres hno T j hj I₀ E₀ s hpr
  have hblow : Blowup.IsBlowupAlongIdealSheaf ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t)
      ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t) :=
    (ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).isBlowup t (by rw [hlen]; exact ht)
  have hNt1 : AlgebraicGeometry.IsNoetherian
      ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
    isNoetherian_ambientBlowupSeq_schemeAt hres hno T j hj I₀ E₀ s hpr (t + 1) (by omega)
  have hnoetherian : TopologicalSpace.NoetherianSpace
      ↥((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have hLNt1 : AlgebraicGeometry.IsLocallyNoetherian
      ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) := inferInstance
  have hNs1 : AlgebraicGeometry.IsNoetherian
      ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.obj (t + 1)) :=
    MarkedSequenceOfBlowups.isNoetherian_schemeAt effectiveCartierSupportContainsNoComponent hV s (t + 1) (by omega)
  have hLNs1 : AlgebraicGeometry.IsLocallyNoetherian
      ((MarkedBlowupSequenceData.ofMarkedSequence s).toBlowupSequenceData.obj (t + 1)) := inferInstance
  have hsm : AlgebraicGeometry.Smooth (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr t) :=
    hgoingUp.smooth_structMap
  have hsncZ : HasStrictNormalCrossingsWith (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr t)
      ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t)
      ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ t) :=
    hgoingUp.hasStrictNormalCrossingsWith_center_boundary hlift ht
  have hsncCons : HasStrictNormalCrossingsWith (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr t)
      ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t) ::
        ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ t).eraseIdx j) :=
    hgoingUp.hasStrictNormalCrossingsWith_center_ker_cons hlift ht
  have hkerle : Scheme.Hom.ker (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t) ≤
      (ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t :=
    ker_embeddingIntoAmbient_le_center hres hno T j hj I₀ E₀ s hpr t
  have hkersucc : Scheme.Hom.ker (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr (t + 1)) =
      Blowup.strictTransform ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t)
        ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t)
        (Scheme.Hom.ker (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t)) :=
    ker_embeddingIntoAmbient_succ hres hno T j hj I₀ E₀ s hpr t ht
  have hps : ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr (t + 1) =
      (ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t ≫
        ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr t :=
    structureMorphism_ambientBlowupSeq_succ hres hno T j hj I₀ E₀ s hpr t
  have hsmc : AlgebraicGeometry.Smooth
      ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t ≫
        ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr t) :=
    smooth_comp_of_isBlowupAlongIdealSheaf hsncZ hblow
  have hsmsucc : AlgebraicGeometry.Smooth
      (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [hps]; exact hsmc
  have hsncSucc : InStrictNormalCrossingPosition (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr (t + 1))
      ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ (t + 1)) := by
    rw [hps, BlowupSequenceData.boundary_succ]
    exact inStrictNormalCrossingPosition_strictTransform_append
      (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr t)
      ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t)
      ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t)
      ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ t) hblow hgoingUp.snc_bdry hsncZ
  have hidxt : j < ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ t).length := hgoingUp.idx_lt
  have hidx : j < ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ (t + 1)).length := by
    have h1 : ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ t).length = E₀.length + t :=
      BlowupSequenceData.boundary_length _ _ _
    have h2 : ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ (t + 1)).length
        = E₀.length + (t + 1) := BlowupSequenceData.boundary_length _ _ _
    omega
  have hmaplen : j < (((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ t).map
      (Blowup.strictTransform ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t)
        ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t))).length := by
    rw [List.length_map]; exact hidxt
  have hj2 : j < ((((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ t).map
        (Blowup.strictTransform ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t)
          ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t))) ++
      [Blowup.exceptionalIdeal ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t)
        ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t)]).length := by
    rw [List.length_append]
    omega
  have hget : ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ (t + 1))[j]'hidx =
      Scheme.Hom.ker (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr (t + 1)) := by
    rw [hkersucc, ← hgoingUp.bdry_getElem]
    refine (List.getElem_of_eq
      (BlowupSequenceData.boundary_succ (ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr) E₀ t) hidx).trans ?_
    exact getElem_map_append_of_lt_length
      (Blowup.strictTransform ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t)
        ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t))
      [Blowup.exceptionalIdeal ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t)
        ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t)]
      ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ t) j hidxt hj2
  have hcen : ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t).comap
      (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
    rw [ambientBlowupSeq_center_eq_imageIdealSheaf hres hno T j hj I₀ E₀ s hpr t]
    exact Blowup.comap_map_of_isClosedImmersion
      (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t) (s.center t)
  have hA : ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ (t + 1)).eraseIdx j =
      List.map (Blowup.strictTransform ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t)
          ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t))
        (((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ t).eraseIdx j) ++
        [Blowup.exceptionalIdeal ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t)
          ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t)] := by
    rw [BlowupSequenceData.boundary_succ, List.eraseIdx_append_of_lt_length hmaplen, List.eraseIdx_map]
  have hB := map_comap_strictTransform_append_exceptionalIdeal
    (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr t)
    ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t)
    ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t)
    (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t)
    (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr (t + 1))
    (s.transitionMapSucc t)
    (embeddingIntoAmbient_comp_blowupMorphism hres hno T j hj I₀ E₀ s hpr t) hkersucc
    (((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ t).eraseIdx j) hsncCons hkerle hblow
  have hbdrysucc : List.map
      (fun D => D.comap (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr (t + 1)))
      (((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ (t + 1)).eraseIdx j) =
      s.boundary (t + 1) := by
    rw [hA, hB, hgoingUp.comap_eraseIdx, hcen]
    exact (s.boundary_succ t ht).symm
  have hKle : ∀ l, l ≤ T.mult →
      ambientDerivIdeal hres hno T j hj I₀ E₀ s hpr l t ≤
        (ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) :=
    fun l hl => hgoingUp.ambientDerivIdeal_le_center_pow hbal hm hV hlift ht l hl
  have hK' : ∀ l, l ≤ T.mult →
      Blowup.exceptionalIdeal ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t)
          ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) *
          ambientDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1) =
        (ambientDerivIdeal hres hno T j hj I₀ E₀ s hpr l t).comap
          ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t) := fun l hl =>
    BlowupSequenceData.pow_exceptionalIdeal_mul_controlledTransform_succ (ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr)
      (derivIdealSheafIterate T.base T.structMap l I₀) (T.mult - l) t
      (hgoingUp.exists_pow_mul_eq_comap_ambientDerivIdeal hbal hm hV hlift ht l hl)
  refine ⟨?_, hidx, ?_, hbdrysucc, hsncSucc, hget, hsmsucc⟩
  · intro l hl i hi
    by_cases hit : i < t
    · exact hgoingUp.divDeriv l hl i hit
    · have hie : i = t := by omega
      rw [hie]
      exact hgoingUp.exists_pow_mul_eq_comap_ambientDerivIdeal hbal hm hV hlift ht l hl
  · intro hsmooth instFt n hn
    have hsmS : AlgebraicGeometry.Smooth
        (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr (t + 1)) := hsmooth
    have hftS : AlgebraicGeometry.LocallyOfFiniteType
        (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr (t + 1)) := instFt
    have hest : ∀ m, m < T.mult →
        derivIdealSheafIterate T.base (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr t) m
            (ambientDerivIdeal hres hno T j hj I₀ E₀ s hpr 0 t) ≤
          ⨆ l ≤ m, logDerivIdealSheafIterate T.base
            (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr t)
            (Scheme.Hom.ker (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t)) (m - l)
            (ambientDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) := by
      intro m hm'
      rw [ambientDerivIdeal_order_zero_eq_controlledTransform]
      exact hgoingUp.deriv_le m hm'
    have key := derivIdealSheafIterate_le_biSup_logDerivIdealSheafIterate_of_blowup
      T.base (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr t)
      ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t)
      ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t))
      (((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).boundaryFrom E₀ t).eraseIdx j)
      hsncCons hkerle hblow T.mult
      (fun l => ambientDerivIdeal hres hno T j hj I₀ E₀ s hpr l t) hKle hest
      (fun l => ambientDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1)) hK' n hn
    have h0 : derivIdealSheafIterate T.base
          (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr (t + 1)) n
          ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).controlledTransform I₀ T.mult (t + 1)) =
        derivIdealSheafIterate T.base
          ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t ≫
            ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr t) n
          (ambientDerivIdeal hres hno T j hj I₀ E₀ s hpr 0 (t + 1)) := by
      rw [ambientDerivIdeal_order_zero_eq_controlledTransform]
      exact derivIdealSheafIterate_congr
        (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr (t + 1))
        ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t ≫
          ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr t) hps n _
    have h1 : (⨆ l ≤ n, logDerivIdealSheafIterate T.base
          ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t ≫
            ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr t)
          (Blowup.strictTransform ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t)
            ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).center t)
            (Scheme.Hom.ker (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr t))) (n - l)
          (ambientDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1))) =
        ⨆ l ≤ n, logDerivIdealSheafIterate T.base
          (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr (t + 1))
          (Scheme.Hom.ker (embeddingIntoAmbient hres hno T j hj I₀ E₀ s hpr (t + 1))) (n - l)
          (ambientDerivIdeal hres hno T j hj I₀ E₀ s hpr l (t + 1)) := by
      rw [hkersucc]
      exact iSup_congr fun l => iSup_congr fun _ =>
        logDerivIdealSheafIterate_congr
          ((ambientBlowupSeq hres hno T j hj I₀ E₀ s hpr).map t ≫
            ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr t)
          (ambientBlowupSeqStructureMorphism hres hno T j hj I₀ E₀ s hpr (t + 1)) hps.symm _ _ _
    exact le_trans (le_of_eq h0) (le_trans key (le_of_eq h1))
end FunctorialResolution.EmbeddedResolution.DivisorReduction.GoingUpInvariant
