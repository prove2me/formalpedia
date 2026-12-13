-- Prove2me | solution 2 for complexMulRealEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:05.953395+00:00
-- url     : https://prove2.me/submissions/c557c248-b74d-40f0-a3a2-4e765c5ccb20

import Mathlib
import Definitions.hex_62.hex_f4.Def_Operator_Crouzeix_SmoothJordanAffine
import Definitions.hex_56.hex_59.Def_Operator_Crouzeix_SmoothJordanPolytopeReduction
import Definitions.hex_12.hex_71.Def_Operator_Crouzeix_SmoothJordanSimilarity
set_option autoImplicit false
open Complex Metric Set
open scoped InnerProductSpace
theorem solution (a : ℂ) (ha : a ≠ 0)
    (z : ℂ) :
    complexMulRealEquiv a ha z = a * z := by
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
  | (try unfold complexMulRealEquiv; first | rfl | simp_all | ring | omega | grind | aesop)
