-- Prove2me | solution 1 for GlobalTheory.ZarhinFam.bar_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:26:01.158237+00:00
-- url     : https://prove2.me/submissions/17baaf46-831e-41ac-a3e8-21a0cee473cd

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
theorem _root_.solution (d : ℕ) (a b : ord d) : bar d (a + b) = bar d a + bar d b := by
  ext1
  simp [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
end GlobalTheory.ZarhinFam
