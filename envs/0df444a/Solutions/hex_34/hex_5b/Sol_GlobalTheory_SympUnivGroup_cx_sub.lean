-- Prove2me | solution 1 for GlobalTheory.SympUnivGroup.cx_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:08:52.396303+00:00
-- url     : https://prove2.me/submissions/5ec2912d-4caf-4c94-9e1b-a4419d81374f

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction
import Theorems.hex_c7.hex_3d.Thm_GlobalTheory_RealEmbeddingLemmaFirst_main
import Theorems.hex_a1.hex_57.Thm_GlobalTheory_RealEmbeddingLemmaSecond_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.SympUnivGroup
variable {g : ℕ}
namespace GlobalTheory.SympUnivGroup
theorem _root_.solution {m n : Type} (M N : Matrix m n ℝ) : cx (M - N) = cx M - cx N := by
  first
  | exact @_root_.GlobalTheory.RealEmbeddingLemmaSecond.main
  | exact _root_.GlobalTheory.RealEmbeddingLemmaSecond.main
  | (apply _root_.GlobalTheory.RealEmbeddingLemmaSecond.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.RealEmbeddingLemmaSecond.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.RealEmbeddingLemmaSecond.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.RealEmbeddingLemmaSecond.main ..)
end GlobalTheory.SympUnivGroup
