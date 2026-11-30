-- Prove2me | solution 1 for GlobalTheory.TorsionForm.fibMat_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:23.763057+00:00
-- url     : https://prove2.me/submissions/20633784-c63c-495a-8c71-38ee1f11233b

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply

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
open Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm
namespace GlobalTheory.TorsionForm
theorem _root_.solution (n : ℕ) {g : ℕ} (a a' : Matrix (Fin g) (Fin g) ℂ) :
    fibMat n a * fibMat n a' = fibMat n (a * a') := by
  simp [fibMat, Matrix.fromBlocks_multiply]
end GlobalTheory.TorsionForm
