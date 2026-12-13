-- Prove2me | solution 2 for numericalRadiusSeminorm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:08.102761+00:00
-- url     : https://prove2.me/submissions/5dd49459-6ce3-43bc-a72e-b069c1d15f24

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Seminorm
import Definitions.hex_bd.hex_0b.Def_Operator_NumericalRange_Bounded
import Definitions.hex_a2.hex_0f.Def_Operator_NumericalRange_Radius
set_option autoImplicit false
open Complex
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem solution (A : E →L[ℂ] E) :
    numericalRadiusSeminorm A = numericalRadius A := by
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
  | (try unfold numericalRadiusSeminorm; try unfold numericalRadius; first | rfl | simp_all | ring | omega | grind | aesop)
