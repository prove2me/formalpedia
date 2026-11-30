-- Prove2me | solution 1 for GlobalTheory.T.ddc_log_vertical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:09:57.601649+00:00
-- url     : https://prove2.me/submissions/9115372e-b77f-4a3c-837a-9e50e3079b99

import Mathlib
import Definitions.hex_e8.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLogVertical
import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_8d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLogVerticalStatement
import Theorems.hex_70.hex_7a.Thm_GlobalTheory_DdcVert_ddc_log_vert


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ} {B : Set E}
    {h : Pt E g → ℝ} (hB : IsOpen B) (hh : ContDiffOn ℝ ∞ h (cov B g))
    (hpos : ∀ P ∈ cov B g, 0 < h P) {b : E} (hb : b ∈ B) (z v w : Fin g → ℂ),
    ddc (fun Q => Real.log (h Q)) (b, z) (0, v) (0, w) =
      (1 / (4 * π)) *
        (fderiv ℝ (fun z' => fderiv ℝ (fun z'' => Real.log (h (b, z''))) z' (Complex.I • v)) z w -
          fderiv ℝ (fun z' => fderiv ℝ (fun z'' => Real.log (h (b, z''))) z' (Complex.I • w)) z v) := by
  first | exact @GlobalTheory.DdcVert.ddc_log_vert | exact GlobalTheory.DdcVert.ddc_log_vert | (intros; apply GlobalTheory.DdcVert.ddc_log_vert <;> assumption)
end _root_.GlobalTheory.T
