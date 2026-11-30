-- Prove2me | solution 1 for ColomboGeneralK2.pfFour_pullback_list
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:21:09.336507+00:00
-- url     : https://prove2.me/submissions/9d4d70f7-beba-496e-9310-237ceb4aeba0

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Theorems.hex_a3.hex_25.Thm_ColomboGeneralK2_pfFour_add
import Theorems.hex_5a.hex_bb.Thm_ColomboGeneralK2_pfFour_weightedPair
import Theorems.hex_1e.hex_8b.Thm_ColomboGeneralK2_pfCross_weighted_pullback

set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}
namespace ColomboGeneralK2
theorem _root_.solution (Z : I → Fin 4 → Fin 2 → R) (w : I → R)
    (ts : List I) :
    pfFour (pullbackList Z w ts) = pairMinorSum Z w ts := by
  induction ts with
  | nil => simp [pullbackList, pairMinorSum, pfFour]
  | cons t ts ih =>
      simp only [pullbackList, pairMinorSum]
      rw [pfFour_add, pfFour_weightedPair, pfCross_weighted_pullback, ih]
      ring
end ColomboGeneralK2
