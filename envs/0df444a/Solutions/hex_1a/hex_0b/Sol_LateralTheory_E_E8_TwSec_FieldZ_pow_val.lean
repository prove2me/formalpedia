-- Prove2me | solution 1 for LateralTheory.E.E8.TwSec.FieldZ.pow_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:00:00.62303+00:00
-- url     : https://prove2.me/submissions/e01b2ab8-e949-4779-995f-4290b0348ce9

import Definitions.hex_5d.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwSecKillCut
import Definitions.hex_5a.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwFieldZPf
import Theorems.hex_f1.hex_c4.Thm_LateralTheory_E_E8_TwSec_FieldZ_prim_isPrim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.E8 LateralTheory.E.E8.TwSec LateralTheory.E.E8.TwSec.FieldZ
variable {q : ℕ} [NeZero q] {K : Type} [CommRing K] [IsDomain K]
namespace LateralTheory.E.E8.TwSec.FieldZ
theorem _root_.solution (ζ : Prim q K) (n : ℕ) : ζ.1 ^ n = ζ.1 ^ ((n : ZMod q).val) := by
  rw [ZMod.val_natCast]
  conv_lhs => rw [← Nat.mod_add_div n q, pow_add, pow_mul, (prim_isPrim ζ).pow_eq_one, one_pow, mul_one]
end LateralTheory.E.E8.TwSec.FieldZ
