-- Prove2me | solution 2 for QEC.Coding.HighDimensionalExpander.CartwrightSteger.frobeniusPowerEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.999634+00:00
-- url     : https://prove2.me/submissions/f824b063-1757-4c20-9246-d01f8caba216

import Definitions.hex_69.hex_a6.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_CyclicAlgebra
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic
import Definitions.hex_16.hex_33.Def_QEC_Coding_HighDimensionalExpander_CartwrightSteger_CyclicAlgebra_FrobeniusCharpoly
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.CartwrightSteger
open scoped MatrixGroups
theorem solution
    (P : BasePrime) (r : Rank) (i : Fin r.matrixRank) :
    frobeniusPowerEquiv P r i = constantFrobenius P r ^ i.val := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold frobeniusPowerEquiv; try unfold constantFrobenius; try unfold i.val; first | rfl | simp_all | ring | omega | grind | aesop)
