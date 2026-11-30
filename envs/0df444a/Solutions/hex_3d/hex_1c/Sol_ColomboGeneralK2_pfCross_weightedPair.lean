-- Prove2me | solution 1 for ColomboGeneralK2.pfCross_weightedPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:19:59.147108+00:00
-- url     : https://prove2.me/submissions/4f6fb086-5f90-4720-8804-4dc77777ef25

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf

set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}
namespace ColomboGeneralK2
theorem _root_.solution (Z : I → Fin 4 → Fin 2 → R) (w : I → R)
    (t u : I) :
    pfCross (weightedPairMatrix Z w t) (weightedPairMatrix Z w u) =
      w t * w u * pairMinor Z t u := by
  simp only [pfCross, weightedPairMatrix, pairMinor]
  ring
end ColomboGeneralK2
