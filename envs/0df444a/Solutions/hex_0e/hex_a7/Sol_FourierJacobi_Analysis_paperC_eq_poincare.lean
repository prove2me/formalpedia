-- Prove2me | solution 1 for FourierJacobi.Analysis.paperC_eq_poincare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T10:49:19.514989+00:00
-- url     : https://prove2.me/submissions/4082e961-e11e-465a-88d5-8fcd3dce1d2a

import Definitions.hex_d5.hex_3e.Def_FourierJacobi_Algebra_UnitaryFinite
import Definitions.hex_56.hex_31.Def_FourierJacobi_Analysis_ValuationSeries
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Theorems.hex_d1.hex_84.Thm_FourierJacobi_Analysis_inverseSqrt_coe_sq

set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Algebra
namespace FourierJacobi.Analysis
theorem _root_.solution (q : ℝ) (hq : 0 ≤ q) :
    paperC q = poincare (inverseSqrt q : ℂ) := by
  have h := inverseSqrt_coe_sq q hq
  unfold paperC poincare
  rw [← h]
  ring
end FourierJacobi.Analysis
