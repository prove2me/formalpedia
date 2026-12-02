-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutEXMT.cd_gram
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:47:33.427327+00:00
-- url     : https://prove2.me/submissions/83d35cd0-3e79-49ab-9a58-59ee9bd3837b

import Definitions.hex_fd.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTA
import Definitions.hex_7e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutEXMTB
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutEXMT
open Formalism.FourierDecayAlt
variable {n : ℕ}
theorem _root_.solution (a b : Fin n) : ContDiff ℝ ∞ (fun Z : Fin n → Fin n → ℂ => gram (Matrix.of Z) a b)  := by
  have hc : ∀ l a : Fin n, ContDiff ℝ ∞ (fun Z : Fin n → Fin n → ℂ => Z l a) :=
    fun l a => (contDiff_apply ℝ ℂ a).comp (contDiff_apply ℝ _ l)
  simp only [P.CutEXMT.gram, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  apply ContDiff.sum
  intro l _
  apply ContDiff.mul
  · have := Complex.conjCLE.contDiff.comp (hc l a)
    simpa [Function.comp_def] using this
  · exact hc l b

