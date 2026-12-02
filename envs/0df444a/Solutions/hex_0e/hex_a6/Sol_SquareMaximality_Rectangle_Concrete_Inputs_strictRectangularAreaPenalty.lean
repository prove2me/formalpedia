-- Prove2me | solution 1 for SquareMaximality.Rectangle.Concrete.Inputs.strictRectangularAreaPenalty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:11:45.390844+00:00
-- url     : https://prove2.me/submissions/4c905a6c-bca9-4636-a0ec-5d7dcb3df727

import Definitions.hex_04.hex_f5.Def_SquareMaximality_Rectangle_Reduction
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Algebra.Order.Field.GeomSum
import Definitions.hex_1c.hex_ca.Def_SquareMaximality_Rectangle_Concrete
import Theorems.hex_0f.hex_60.Thm_SquareMaximality_Rectangle_AnalyticInputs_strictRectangularAreaPenalty_of_analyticInputs


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Concrete
open SquareMaximality.Rectangle.Concrete.Inputs
variable {κ : ℝ} (h : Inputs κ)
namespace SquareMaximality.Rectangle.Concrete.Inputs
theorem _root_.solution (h : Inputs κ) : StrictRectangularAreaPenalty κ :=
  h.toAnalyticInputs.strictRectangularAreaPenalty_of_analyticInputs
end SquareMaximality.Rectangle.Concrete.Inputs
