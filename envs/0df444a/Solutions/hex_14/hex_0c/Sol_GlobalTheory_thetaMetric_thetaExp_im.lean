-- Prove2me | solution 1 for GlobalTheory.thetaMetric_thetaExp_im
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:34:50.722907+00:00
-- url     : https://prove2.me/submissions/05cf2984-40f2-417b-8ca0-521b14e79bac

import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricTranslationInvariant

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
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (x : Fl g) (z : Fin g → ℂ) :
    (thetaExp τ x z).im =
      -(((fun i => x (Sum.inl i)) ᵥ* (τ.map Complex.im)) ⬝ᵥ fun i => x (Sum.inl i)) / 2 -
        (fun i => x (Sum.inl i)) ⬝ᵥ fun i => (z i).im := by
  simp [thetaExp, Matrix.vecMul, dotProduct, Complex.im_sum]
end GlobalTheory
