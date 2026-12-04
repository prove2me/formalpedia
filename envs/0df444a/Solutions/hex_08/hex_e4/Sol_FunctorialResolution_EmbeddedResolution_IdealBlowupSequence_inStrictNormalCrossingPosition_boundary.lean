-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.IdealBlowupSequence.inStrictNormalCrossingPosition_boundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:42:48.225276+00:00
-- url     : https://prove2.me/submissions/2f4b3826-9864-4e40-9b59-22425dd085e2

import Mathlib
import Definitions.hex_70.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_NoetherianBlowup
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_62.hex_27.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupSmoothness
import Definitions.hex_e9.hex_50.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictNormalCrossingsBlowup
import Definitions.hex_d2.hex_26.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_CoordinateDivisorSmoothness
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_eb.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequenceBoundary
import Theorems.hex_41.hex_2b.Thm_FunctorialResolution_EmbeddedResolution_inStrictNormalCrossingPosition_comp_iso_hom
import Theorems.hex_93.hex_cd.Thm_FunctorialResolution_EmbeddedResolution_IdealBlowupSequence_structureMorphism_zero
import Theorems.hex_6d.hex_13.Thm_FunctorialResolution_EmbeddedResolution_IdealBlowupSequence_structureMorphism_succ
import Theorems.hex_3d.hex_6d.Thm_FunctorialResolution_EmbeddedResolution_IdealBlowupSequence_boundary_succ_eq_map_strictTransform_append
import Theorems.hex_15.hex_02.Thm_FunctorialResolution_EmbeddedResolution_IdealBlowupSequence_hasStrictNormalCrossingsWith_center
import Theorems.hex_52.hex_f6.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_isBlowupAlongIdealSheaf_blowupMorphism
import Theorems.hex_c8.hex_a4.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_projectionToBase_zero
import Theorems.hex_67.hex_66.Thm_FunctorialResolution_EmbeddedResolution_inStrictNormalCrossingPosition_strictTransform_append


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.IdealBlowupSequence
variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}
namespace FunctorialResolution.EmbeddedResolution.IdealBlowupSequence
theorem _root_.solution [AlgebraicGeometry.Smooth p] (s : IdealBlowupSequence p I E)
    (hE : InStrictNormalCrossingPosition p E)
    (hN : ∀ i, i ≤ s.toSequenceOfBlowups.length → NoetherianSpace ↥(s.toSequenceOfBlowups.schemeAt i)) :
    ∀ i, i ≤ s.toSequenceOfBlowups.length → InStrictNormalCrossingPosition (s.structureMorphism i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hb : s.boundary 0 = E.map (fun D => D.comap s.toSequenceOfBlowups.isoZero.hom) := by
      rw [s.boundary_zero, SequenceOfBlowups.projectionToBase_zero]
    rw [hb, structureMorphism_zero]
    exact inStrictNormalCrossingPosition_comp_iso_hom p s.toSequenceOfBlowups.isoZero E hE
  | succ n ih =>
    intro hi
    have hn : n < s.toSequenceOfBlowups.length := hi
    have : NoetherianSpace ↥(s.toSequenceOfBlowups.schemeAt (n + 1)) := hN (n + 1) hi
    have key := inStrictNormalCrossingPosition_strictTransform_append (s.structureMorphism n)
      (s.toSequenceOfBlowups.transitionMapSucc n) (s.toSequenceOfBlowups.center n) (s.boundary n)
      (s.toSequenceOfBlowups.isBlowupAlongIdealSheaf_blowupMorphism n hn) (ih (le_of_lt hn))
      (s.hasStrictNormalCrossingsWith_center n hn)
    rw [structureMorphism_succ, s.boundary_succ_eq_map_strictTransform_append n hn]
    exact key
end FunctorialResolution.EmbeddedResolution.IdealBlowupSequence
