-- Prove2me | solution 1 for NRR.EMP.NormalizedWeightSpace.coe_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:18:24.556531+00:00
-- url     : https://prove2.me/submissions/f0343d23-a916-4f68-9775-1c8b872b1459

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_65.hex_8a.Def_NRR_EMP_NormalizedAreaDeviation

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP
open NRR.EMP.NormalizedWeightSpace
namespace NRR.EMP.NormalizedWeightSpace
theorem _root_.solution :
    ((zero n : EMP.NormalizedWeightSpace n) : Fin n → ℝ) = 0 :=
  rfl
end NRR.EMP.NormalizedWeightSpace
