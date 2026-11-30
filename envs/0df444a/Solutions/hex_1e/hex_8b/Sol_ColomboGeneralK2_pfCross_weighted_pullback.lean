-- Prove2me | solution 1 for ColomboGeneralK2.pfCross_weighted_pullback
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:20:43.402122+00:00
-- url     : https://prove2.me/submissions/3d7ce0cb-eb0e-48f9-b841-a5b889d7917d

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
import Theorems.hex_97.hex_03.Thm_ColomboGeneralK2_pfCross_add_right
import Theorems.hex_3d.hex_1c.Thm_ColomboGeneralK2_pfCross_weightedPair

set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}
namespace ColomboGeneralK2
theorem _root_.solution (Z : I → Fin 4 → Fin 2 → R) (w : I → R)
    (t : I) (ts : List I) :
    pfCross (weightedPairMatrix Z w t) (pullbackList Z w ts) =
      (ts.map fun u ↦ w t * w u * pairMinor Z t u).sum := by
  induction ts with
  | nil => simp [pullbackList, pfCross]
  | cons u us ih =>
      simp only [pullbackList, List.map_cons, List.sum_cons]
      rw [pfCross_add_right, pfCross_weightedPair, ih]
end ColomboGeneralK2
