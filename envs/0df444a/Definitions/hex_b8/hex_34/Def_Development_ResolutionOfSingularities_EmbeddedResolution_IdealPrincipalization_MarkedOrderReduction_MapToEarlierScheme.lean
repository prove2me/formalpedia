-- Prove2me | Definitions.hex_b8.hex_34.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MapToEarlierScheme
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_MapToEarlierScheme
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T18:36:18.185712+00:00
-- url     : https://prove2.me/theorems/b8342b18-e126-5c9d-886b-53db005dae70
-- title:
--   Map To Earlier Scheme
-- statement:
--   Definitions and structural lemmas for Map To Earlier Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/IdealPrincipalization/MarkedOrderReduction/MapToEarlierScheme.lean

import Mathlib
import Definitions.hex_ce.hex_73.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupBasic
import Definitions.hex_08.hex_c9.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupProperties
import Definitions.hex_4d.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_ClopenRestriction
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_be.hex_8d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransform
import Definitions.hex_34.hex_e1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_StrictTransformOffCenter
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_c1.hex_44.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_BlowupFlatBaseChange
import Definitions.hex_34.hex_69.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_ControlledTransform
import Definitions.hex_5b.hex_0b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrictTransformCharts_StrictTransformFlatBaseChange
import Definitions.hex_e6.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatBaseChange
import Definitions.hex_05.hex_63.Def_Development_ResolutionOfSingularities_Foundations_Schemes_IdealSheafData
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_56.hex_c2.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DimensionRecursion
import Definitions.hex_dd.hex_4a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_DivisorReduction_DivisorReductionSequence
import Definitions.hex_37.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedOrderReduction_SequenceOfBlowupsPullback
import Definitions.hex_ad.hex_15.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_BoundaryRelabeling
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace SequenceOfBlowupsPullback
variable {X X' : Scheme.{u}} {φ : X' ⟶ X}
def mapToEarlierScheme {s' : SequenceOfBlowups X'} {s : SequenceOfBlowups X} (c : SequenceOfBlowupsPullback φ s' s)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.schemeAt j ⟶ s.schemeAt i :=
  c.map j hj ≫ s.transitionMap hi
def markedMapToEarlierScheme {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : MarkedBlowupSequenceData p I m E) (s' : MarkedBlowupSequenceData q I' m E')
    (c : SequenceOfBlowupsPullback g s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups s.toMarkedSequenceOfBlowups.toSequenceOfBlowups)
    (j : ℕ) (hj : j ≤ s'.length) (i : ℕ) (hi : i ≤ c.idx j) : s'.obj j ⟶ s.obj i :=
  c.mapToEarlierScheme j hj i hi
def markedMap {k k' : Type u} [Field k] [Field k'] {A B : Scheme.{u}}
    {p : A ⟶ Spec (CommRingCat.of k)} {q : B ⟶ Spec (CommRingCat.of k')} {g : B ⟶ A}
    {I : A.IdealSheafData} {I' : B.IdealSheafData} {m : ℕ} {E : List A.IdealSheafData}
    {E' : List B.IdealSheafData} (s : MarkedBlowupSequenceData p I m E) (s' : MarkedBlowupSequenceData q I' m E')
    (c : SequenceOfBlowupsPullback g s'.toMarkedSequenceOfBlowups.toSequenceOfBlowups s.toMarkedSequenceOfBlowups.toSequenceOfBlowups)
    (j : ℕ) (hj : j ≤ s'.length) : s'.obj j ⟶ s.obj (c.idx j) :=
  c.map j hj
end SequenceOfBlowupsPullback
end FunctorialResolution.EmbeddedResolution
end


