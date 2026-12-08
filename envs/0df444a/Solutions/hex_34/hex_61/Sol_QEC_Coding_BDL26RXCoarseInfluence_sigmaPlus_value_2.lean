-- Prove2me | solution 2 for QEC.Coding.BDL26RXCoarseInfluence.sigmaPlus_value
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T05:27:20.80868+00:00
-- url     : https://prove2.me/submissions/b1cebd4a-5313-45e7-a2fd-d9ceb0bc24ae

import Definitions.hex_24.hex_72.Def_QEC_Coding_FiniteAlternatingConstruction_RXDecoderAdapter
import Definitions.hex_40.hex_49.Def_QEC_Coding_FiniteAlternatingConstruction_RXCoarseInfluence
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RXCoarseInfluence
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26RXDecoderAdapter MultiscaleDecoder RXCoarseGraining
open RXCoarseGraining.RXCoarseGrainingData
open scoped Classical BigOperators
theorem solution (S : OddScale) (depth : Nat) (i : StepIndex depth)
    (sigma : (indexedFamily S depth).Syndrome i.succ) (q : FamilyQ S depth i.succ) :
    (sigmaPlus S depth i sigma q).val = sigma.val + basisSyndrome S depth i q := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
