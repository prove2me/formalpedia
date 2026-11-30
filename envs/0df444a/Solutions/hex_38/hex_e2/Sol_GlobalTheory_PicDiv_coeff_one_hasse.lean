-- Prove2me | solution 1 for GlobalTheory.PicDiv.coeff_one_hasse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:10:58.426261+00:00
-- url     : https://prove2.me/submissions/8d0443b7-bbee-4c76-addd-ce6ec2c28e88

import Mathlib
import Definitions.hex_be.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffHasse
import Theorems.hex_f2.hex_52.Thm_GlobalTheory_PicDiv_coeff_hasse

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PicDiv
variable {R : Type*} [CommRing R]
namespace GlobalTheory.PicDiv
theorem _root_.solution (l : ℕ) (φ : PowerSeries R) :
    PowerSeries.coeff 1 (hasse l φ) = ((l + 1 : ℕ) : R) * PowerSeries.coeff (l + 1) φ := by
  rw [coeff_hasse, add_comm 1 l, Nat.choose_succ_self_right]
end GlobalTheory.PicDiv
