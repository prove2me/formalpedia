-- Prove2me | solution 2 for QEC.Coding.BDL26TransposedStoppedDecoder.Coordinates.rzDualFace_right_inverse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:26:32.745573+00:00
-- url     : https://prove2.me/submissions/5deffce2-0147-45bf-9b7e-8e8364a31a8c

import Definitions.hex_d5.hex_df.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter_Reindex
import Definitions.hex_16.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_RXPresentationCochain
import Definitions.hex_a1.hex_ee.Def_QEC_Coding_FiniteAlternatingConstruction_RZDecoderAdapter
import Definitions.hex_3f.hex_77.Def_QEC_Coding_FiniteAlternatingConstruction_TransposedStoppedDecoder_Coordinates
import Theorems.hex_4d.hex_a2.Thm_QEC_Locality_NoEdgeBetween_symm

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26TransposedStoppedDecoder QEC.Coding.BDL26TransposedStoppedDecoder.Coordinates
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity
open BDL26RXLocalReplacement hiding Two
open BDL26RZLocalReplacement hiding Two
open BDL26RZMap1CoordinateBridge hiding Two
open BDL26RXDecoderAdapter
open MultiscaleDecoder (BDL26Field)
open scoped Classical BigOperators
theorem solution (P : TannerSquarePresentation) (S : OddScale)
    (f : RXFace (transposePresentation P) S) :
    rzDualFace P S ((rzDualFace P S).symm f) = f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
