-- Prove2me | solution 1 for GlobalTheory.binQuad_represents_unit_of_finite_reduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:49:07.178325+00:00
-- url     : https://prove2.me/submissions/3751ef55-b381-4c3a-9e37-30739fe2ec9b

import Mathlib
import Definitions.hex_8e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FieldCase
import Definitions.hex_b9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BinQuadRepresentsUnitOfFiniteReduced
import Theorems.hex_b9.hex_a3.Thm_GlobalTheory_FieldCaseReduction_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (S : Type) [CommRing S] [Finite S]
    [IsReduced S] (t m f : S) (hd : IsUnit (t ^ 2 - 4 * m)) (hf : IsUnit f) :
    ∃ a b : S, a ^ 2 + t * a * b + m * b ^ 2 = f := by
  first
  | exact @_root_.GlobalTheory.FieldCaseReduction.main
  | exact _root_.GlobalTheory.FieldCaseReduction.main
  | (apply _root_.GlobalTheory.FieldCaseReduction.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.FieldCaseReduction.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.FieldCaseReduction.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.FieldCaseReduction.main ..)
end GlobalTheory
