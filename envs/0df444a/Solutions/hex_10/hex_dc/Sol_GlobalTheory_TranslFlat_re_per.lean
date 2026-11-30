-- Prove2me | solution 1 for GlobalTheory.TranslFlat.re_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:30:42.972332+00:00
-- url     : https://prove2.me/submissions/7bc553b9-cb2c-4178-9cc5-868b56beac20

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_45.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationPreservesFlatForm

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
noncomputable section
open GlobalTheory GlobalTheory.TranslFlat
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.TranslFlat
theorem _root_.solution (τ : Matrix (Fin g) (Fin g) ℂ) (x : Fl g) :
    (fun i => (per τ x i).re) = (fun i => x (Sum.inl i)) ᵥ* τ.map Complex.re + fun i => x (Sum.inr i) := by
  ext i; simp [per, Matrix.vecMul, dotProduct, Complex.re_sum]
end GlobalTheory.TranslFlat
