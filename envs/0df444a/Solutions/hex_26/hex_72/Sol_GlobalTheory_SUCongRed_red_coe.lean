-- Prove2me | solution 1 for GlobalTheory.SUCongRed.red_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:14:06.147883+00:00
-- url     : https://prove2.me/submissions/1dba55b3-d4a2-4178-89c4-85ef7cb4b44a

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_e2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewTangentReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCongRed
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.SUCongRed
theorem _root_.solution (S : Subring A) (ϖ : A) (s : S) :
    red S ϖ (s : A) = Ideal.Quotient.mk (piIdeal S ϖ) s := by
  unfold red; rw [dif_pos s.2]
end GlobalTheory.SUCongRed
