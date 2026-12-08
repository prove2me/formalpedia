-- Prove2me | solution 3 for QEC.Coding.BDL26OriginalPieceSubsumObstruction.outputPieceSubsum_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:00:33.438554+00:00
-- url     : https://prove2.me/submissions/ea79a64b-869e-46f5-9f34-82461228f6b5

import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_6e.hex_5d.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_UniformComponentMask
import Definitions.hex_cd.hex_51.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_CanonicalHistoryMarks_Consistency
import Definitions.hex_75.hex_3b.Def_QEC_Coding_FiniteAlternatingConstruction_OwnerIncidenceMasks_OriginalPieceSubsumObstruction
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26OriginalPieceSubsumObstruction
open BDL26FiniteTannerSquare BDL26DecodingGraph BDL26IndexedDecoder
open BDL26OwnerIncidenceMasks BDL26UniformHistoryObstruction MultiscaleDecoder
open scoped Classical BigOperators
theorem solution (S : OddScale) (depth : Nat) (i : StepIndex depth)
    (O : AssemblyStepOutput (indexedDecoderData S depth) i) :
    outputPieceSubsum S depth i O ∅ = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold outputPieceSubsum; try unfold depth; first | rfl | simp_all | ring | omega | grind | aesop)
