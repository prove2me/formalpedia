-- Prove2me | solution 1 for NRR.continuous_EMP_areaVec_weights
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:54:31.535813+00:00
-- url     : https://prove2.me/submissions/d56e66a7-12ac-495a-9566-11c1b704bb50

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Theorems.hex_a4.hex_3a.Thm_NRR_PowerDiagram_continuous_areaVec_weights


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
namespace NRR
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (hs : Function.Injective s) :
    Continuous fun w : Fin n → ℝ => EMP.areaVec K s w :=
  NRR.PowerDiagram.continuous_areaVec_weights K s hs
end NRR
