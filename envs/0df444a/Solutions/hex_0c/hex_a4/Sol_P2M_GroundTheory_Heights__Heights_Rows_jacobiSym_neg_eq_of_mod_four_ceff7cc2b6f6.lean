-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Rows_jacobiSym_neg_eq_of_mod_four_ceff7cc2b6f6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:43:08.820487+00:00
-- url     : https://prove2.me/submissions/de3310b0-8e9f-4599-8f91-511e49fc6b17

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
import Definitions.hex_01.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_QuadraticFields_SqfDiscr
import Definitions.hex_91.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_QuadraticFields_SqfZetaFactor
import Definitions.hex_45.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_QuadraticFields_PSqfZetaFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Rows
namespace GroundTheory.Heights₂.Heights.Rows
theorem _root_.solution {p d : ℕ} (hp : Odd p) (hd4 : d % 4 = 3) :
    jacobiSym (-(d : ℤ)) p = jacobiSym p d := by
  rw [jacobiSym.neg _ hp]
  have hdo : Odd d := Nat.odd_iff.mpr (by omega)
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hp) with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h, one_mul, jacobiSym.quadratic_reciprocity_one_mod_four' hdo h]
  · rw [ZMod.χ₄_nat_three_mod_four h, jacobiSym.quadratic_reciprocity_three_mod_four hd4 h]
    ring
end GroundTheory.Heights₂.Heights.Rows
