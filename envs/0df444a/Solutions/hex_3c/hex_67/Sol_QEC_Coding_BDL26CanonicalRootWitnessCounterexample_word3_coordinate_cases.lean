-- Prove2me | solution 1 for QEC.Coding.BDL26CanonicalRootWitnessCounterexample.word3_coordinate_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-11T06:11:41.338865+00:00
-- url     : https://prove2.me/submissions/7c09a078-c350-4b8e-afb9-7cf3fe106026

import Definitions.hex_65.hex_47.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks
import Definitions.hex_44.hex_1b.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformIsolation
import Definitions.hex_44.hex_51.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalRootWitnessCounterexample

set_option autoImplicit false
attribute [local irreducible] QEC.Coding.BDL26CanonicalHistoryMarks.rootComponent
open QEC QEC.Coding QEC.Coding.BDL26CanonicalRootWitnessCounterexample
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26TannerLocalRegularity BDL26RZLocalReplacement
open BDL26RXDecoderAdapter BDL26RZDecoderAdapter BDL26ReplacementSupport
open BDL26OwnerIncidenceMasks MultiscaleDecoder
open RXCoarseGraining RXCoarseGrainingData
open scoped Classical BigOperators
noncomputable section
open BDL26RZMap1CoordinateBridge BDL26ReplacementCochainMaps
open BDL26RXLocalReplacement BDL26RXStagedRestriction
namespace QEC.Coding.BDL26CanonicalRootWitnessCounterexample
theorem _root_.solution (S : OddScale) (p : FamilyZ S 4 level3) :
    (∃ x f, p = xFace3 S x f) ∨ (∃ q e, p = qEdge3 S q e) ∨
      (∃ z b, p = ((A S).induced.zPairEquiv (z,b)).val) := by
  rcases p with (⟨x,f⟩ | ⟨q,e⟩) | ⟨z,b⟩
  · exact Or.inl ⟨x,f,rfl⟩
  · exact Or.inr (Or.inl ⟨q,e,rfl⟩)
  · exact Or.inr (Or.inr ⟨z,b,rfl⟩)
end QEC.Coding.BDL26CanonicalRootWitnessCounterexample
