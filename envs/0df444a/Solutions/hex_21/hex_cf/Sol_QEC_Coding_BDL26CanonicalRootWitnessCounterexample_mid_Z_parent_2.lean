-- Prove2me | solution 2 for QEC.Coding.BDL26CanonicalRootWitnessCounterexample.mid_Z_parent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:31:27.953633+00:00
-- url     : https://prove2.me/submissions/80bf76ab-820d-49ac-ab5f-3c91adeeeb1c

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
theorem solution (S : OddScale) :
    parent S 2 (zVertex S 2 (r2 S)) = some (zVertex S 1 (baseRetainedZ S)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
