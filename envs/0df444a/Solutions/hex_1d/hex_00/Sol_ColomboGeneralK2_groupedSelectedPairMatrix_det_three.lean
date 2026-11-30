-- Prove2me | solution 1 for ColomboGeneralK2.groupedSelectedPairMatrix_det_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:30:11.209299+00:00
-- url     : https://prove2.me/submissions/87243052-71d5-478e-a803-ee8f8c737d9e

import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.GroupTheory.Perm.Fin
import Definitions.hex_92.hex_d8.Def_ColomboGeneralK2_OddDeBruijnShuffle
import Theorems.hex_e6.hex_71.Thm_ColomboGeneralK2_groupedSelectedPairMatrix_det

set_option autoImplicit true
open ColomboGeneralK2
open scoped BigOperators
noncomputable section
namespace ColomboGeneralK2
theorem _root_.solution {R I : Type*} [CommRing R]
    (Z : I → Fin 6 → Fin 2 → R) (pairs : List.Vector I 3) :
    (groupedSelectedPairMatrix Z pairs).det =
      -(selectedPairMatrix Z pairs).det := by
  rw [groupedSelectedPairMatrix_det]
  norm_num [Nat.choose, pow_succ]
end ColomboGeneralK2
