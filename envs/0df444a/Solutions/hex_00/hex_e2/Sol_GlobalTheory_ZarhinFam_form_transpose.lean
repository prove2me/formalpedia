-- Prove2me | solution 1 for GlobalTheory.ZarhinFam.form_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:31:14.867493+00:00
-- url     : https://prove2.me/submissions/d56a3128-02f4-44e4-b945-e7f5ac6a1c56

import Mathlib
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntMatrixTransposeMulEqSmulOne
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem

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
open GlobalTheory GlobalTheory.ZarhinFam
namespace GlobalTheory.ZarhinFam
theorem _root_.solution (d : ℕ) : (form d)ᵀ = form d := by
  simp [form, fromBlocks_transpose]
end GlobalTheory.ZarhinFam
