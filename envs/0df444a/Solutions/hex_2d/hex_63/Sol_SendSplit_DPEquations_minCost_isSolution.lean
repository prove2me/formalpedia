-- Prove2me | solution 1 for SendSplit.DPEquations.minCost_isSolution
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T06:21:31.096646+00:00
-- url     : https://prove2.me/submissions/78e4b687-c114-4093-80be-7ef70fd8c68c

import Mathlib
import Definitions.hex_a9.hex_91.Def_SendSplit_DPEquations_Network
import Definitions.hex_74.hex_d4.Def_SendSplit_DPEquations_Subproblem
import Definitions.hex_a5.hex_4e.Def_SendSplit_DPEquations_Equations
import Theorems.hex_4a.hex_a3.Thm_SendSplit_DPEquations_theorem2_dp_equations
namespace SendSplit.DPEquations

theorem _root_.solution {n : ℕ} (A : Finset (Fin n × Fin n))
    (c : Fin n → Fin n → ℝ → ℝ) (r : Fin n → ℝ)
    (hA : IsGraph A) (hc : IsConcaveArcCost A c)
    (hmin : ∃ x, IsMinCostFlow A c r x) :
    IsSolution A c r (minCost A c r) := by
  first
  | exact ((SendSplit.DPEquations.theorem2_dp_equations A c r hA hc hmin)).1
  | (intros; exact ((SendSplit.DPEquations.theorem2_dp_equations A c r hA hc hmin)).1)
  | (apply SendSplit.DPEquations.theorem2_dp_equations <;> first | assumption | infer_instance)

end SendSplit.DPEquations
