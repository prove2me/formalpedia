-- Prove2me | solution 2 for SumProduct.unitBox_eq_cubeSection
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:47:33.312529+00:00
-- url     : https://prove2.me/submissions/47849545-71b3-4881-aee7-8a17fd61e25f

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
