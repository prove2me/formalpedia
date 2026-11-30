-- Prove2me | solution 1 for LeastSquares.criticalRadius_pos_of_exists
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:20:24.909038+00:00
-- url     : https://prove2.me/submissions/4dc313fe-74ee-4568-8fb2-cecd1698148a

import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_b1.hex_36.Def_SLT_LeastSquares_SubGaussianity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {n : ℕ} {σ : ℝ} {H : Set (X → ℝ)} {x : Fin n → X}
    (h : CriticalRadiusExists n σ H x) :
    0 < criticalRadius n σ H x :=
  h.pos
end LeastSquares
