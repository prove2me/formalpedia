-- Prove2me | solution 1 for GlobalTheory.FlatTopPower.wedgePow_eq_zero_of_not_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:05:45.15974+00:00
-- url     : https://prove2.me/submissions/97d3542c-e1a1-4bd0-915a-024d962761ed

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_80.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormWedgePowerVanishes
import Theorems.hex_99.hex_27.Thm_GlobalTheory_FlatTopPower_wedgePow_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatTopPower
variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
namespace GlobalTheory.FlatTopPower
theorem _root_.solution (α : T [⋀^Fin 2]→L[ℝ] ℝ) (k : ℕ)
    (v : Fin k × Fin 2 → T) (hv : ¬ LinearIndependent ℝ v) : wedgePow α k v = 0 := by
  rw [wedgePow_eq, AlternatingMap.map_linearDependent _ v hv, mul_zero]
end GlobalTheory.FlatTopPower
