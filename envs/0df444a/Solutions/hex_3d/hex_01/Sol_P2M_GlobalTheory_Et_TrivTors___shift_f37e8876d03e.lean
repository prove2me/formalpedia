-- Prove2me | solution 1 for P2M_GlobalTheory_Et_TrivTors___shift_f37e8876d03e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:15:00.980437+00:00
-- url     : https://prove2.me/submissions/a0a2a040-3780-4369-a255-efad70b3a1ab

import Mathlib
import Definitions.hex_58.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.Et GlobalTheory.Et.TrivTors
variable {n : ℕ} {V : Scheme.{0}}
namespace GlobalTheory.Et.TrivTors
theorem _root_.solution (k h : ZMod n) :
    Sigma.ι (fun _ : ZMod n => V) h ≫ shift n V k = Sigma.ι (fun _ : ZMod n => V) (h + k) := by
  simp [shift]
end GlobalTheory.Et.TrivTors
