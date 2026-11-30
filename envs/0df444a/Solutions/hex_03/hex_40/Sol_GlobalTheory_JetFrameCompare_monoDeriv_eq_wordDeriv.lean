-- Prove2me | solution 1 for GlobalTheory.JetFrameCompare.monoDeriv_eq_wordDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:53:44.693042+00:00
-- url     : https://prove2.me/submissions/bb8cf14a-418f-44b3-90d9-bb04e5591bee

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TaylorCoefficientForms
import Definitions.hex_d3.hex_1c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorCoordinateForms
import Definitions.hex_0c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumTaylorCoordinateSpaceEntire
import Definitions.hex_6f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfUnitCoord
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_ThetaConj_CjF_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped ComplexConjugate Real
noncomputable section
open GlobalTheory GlobalTheory.JetFrameCompare
open GlobalTheory.IndefiniteRowSideFullHecke Formalism.DimensionVariation
variable {E κ W : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
omit [FiniteDimensional ℂ E]
namespace GlobalTheory.JetFrameCompare
theorem _root_.solution [Fintype κ] (v : κ → E) (e : κ → ℕ) (F : E → ℂ) :
    TaylorCoefficientForms.monoDeriv v e F = TensorCoordinateForms.wordDeriv v (stdWord e) F := by
  unfold TaylorCoefficientForms.monoDeriv TensorCoordinateForms.wordDeriv stdWord
  induction (univ : Finset κ).toList with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldr_cons, List.flatMap_cons, List.foldr_append, ← ih]
    generalize List.foldr (fun x G => (TaylorCoefficientForms.dirDeriv (v x))^[e x] G) F l = G
    induction e x with
    | zero => rfl
    | succ n ihn => rw [Function.iterate_succ_apply', List.replicate_succ, List.foldr_cons, ← ihn]; rfl
end GlobalTheory.JetFrameCompare
