-- Prove2me | solution 1 for GlobalTheory.ZarhinFam.formInv_mul_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:23.73224+00:00
-- url     : https://prove2.me/submissions/4ffdbd61-a9b9-4010-8702-c5e35b08fd39

import Mathlib
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntMatrixTransposeMulEqSmulOne
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormMulTransposeMulFormInvMem
import Theorems.hex_b5.hex_c5.Thm_GlobalTheory_ZarhinFam_form_mul_formInv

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
theorem _root_.solution {d : ℕ} (hd : 0 < d) : formInv d * form d = 1 :=
  mul_eq_one_comm.mp (form_mul_formInv hd)
end GlobalTheory.ZarhinFam
