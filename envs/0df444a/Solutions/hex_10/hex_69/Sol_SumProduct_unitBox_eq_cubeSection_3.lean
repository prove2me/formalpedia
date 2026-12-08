-- Prove2me | solution 3 for SumProduct.unitBox_eq_cubeSection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:22:33.269342+00:00
-- url     : https://prove2.me/submissions/7947ffb8-ebfd-4369-b944-53f0f3d6b323

import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
import Definitions.hex_84.hex_4e.Def_SumProduct_CubeSection
set_option autoImplicit true
open MeasureTheory
open scoped Pointwise
open SumProduct
variable {ι : Type*} [Fintype ι]
open scoped Classical
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
theorem solution (K : Type*) [Field K] [NumberField K] (r : ℝ) :
    unitBox K r = cubeSection {w : InfinitePlace K // w ≠ w₀} r := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold InfinitePlace; first | rfl | ring | abel | norm_num | simp_all | grind)
