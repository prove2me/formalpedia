-- Prove2me | solution 1 for LeastSquares.ratio_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:07:58.694153+00:00
-- url     : https://prove2.me/submissions/02d52816-2df3-4159-9dad-3711936cc287

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {δ t : ℝ} (hδt : δ ≤ t) (ht : 0 < t) : δ / t ≤ 1 :=
  div_le_one_of_le₀ hδt (le_of_lt ht)
end LeastSquares
