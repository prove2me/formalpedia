-- Prove2me | solution 1 for GlobalTheory.CurvInterp.gnorm_dualGram_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:09:54.285289+00:00
-- url     : https://prove2.me/submissions/f8bfd2b2-0800-4b76-9cf4-1175f338caa9

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransfer
import Theorems.hex_10.hex_33.Thm_GlobalTheory_CurvInterp_form_dualGram_star_self
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurvInterp
variable {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.CurvInterp
theorem _root_.solution {M : Matrix n n ℂ} (hH : M.IsHermitian) (hM : IsUnit M.det)
    (y : n → ℂ) : gnorm (dualGram M) (star (Mᵀ *ᵥ y)) = gnorm M y := by
  rw [gnorm, gnorm, form_dualGram_star_self hH hM]
end GlobalTheory.CurvInterp
