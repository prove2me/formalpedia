-- Prove2me | solution 1 for NRR.EMP.addConstWeight_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:11:48.497222+00:00
-- url     : https://prove2.me/submissions/6c95ab46-92a4-4dc2-a059-acd632b32b19

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_6d.hex_47.Def_NRR_PowerDiagram
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_ea.hex_ea.Def_NRR_EMP_WeightShift

set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR
variable {n : ℕ}
open NRR.EMP
namespace NRR.EMP
theorem _root_.solution (w : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    addConstWeight w c i = w i + c := rfl
end NRR.EMP
