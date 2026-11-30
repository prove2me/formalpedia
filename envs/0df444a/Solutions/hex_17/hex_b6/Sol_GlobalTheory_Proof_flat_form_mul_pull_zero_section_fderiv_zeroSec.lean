-- Prove2me | solution 1 for GlobalTheory.Proof.flat_form_mul_pull_zero_section.fderiv_zeroSec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:35:37.499786+00:00
-- url     : https://prove2.me/submissions/44a015bf-9170-42cf-8349-9424149a245a

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_6e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSection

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
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.flat_form_mul_pull_zero_section
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace GlobalTheory.Proof.flat_form_mul_pull_zero_section
theorem _root_.solution (b : E) :
    fderiv ℝ (zeroSec g) b = ContinuousLinearMap.inl ℝ E (Fin g → ℂ) :=
  (hasFDerivAt_prodMk_left (𝕜 := ℝ) b (0 : Fin g → ℂ)).fderiv
end GlobalTheory.Proof.flat_form_mul_pull_zero_section
