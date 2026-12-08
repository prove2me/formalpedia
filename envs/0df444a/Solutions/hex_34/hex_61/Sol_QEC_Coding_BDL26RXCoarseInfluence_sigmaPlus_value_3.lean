-- Prove2me | solution 3 for QEC.Coding.BDL26RXCoarseInfluence.sigmaPlus_value
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:35:18.869324+00:00
-- url     : https://prove2.me/submissions/d6211d65-b775-4d1e-924c-b257d39c4e8b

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sigmaPlus; try unfold depth; try unfold sigma; first | rfl | ring | abel | norm_num | simp_all | grind)
