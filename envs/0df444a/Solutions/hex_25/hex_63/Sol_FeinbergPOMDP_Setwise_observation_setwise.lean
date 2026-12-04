-- Prove2me | solution 1 for FeinbergPOMDP.Setwise.observation_setwise
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T07:49:16.587769+00:00
-- url     : https://prove2.me/submissions/9f872362-7e31-4f81-84ff-0f0b6f9cb775

import Mathlib
import Definitions.hex_02.hex_33.Def_FeinbergPOMDP_Setwise_Model
import Theorems.hex_d9.hex_27.Thm_FeinbergPOMDP_Setwise_example_4_1
namespace FeinbergPOMDP.Setwise

open MeasureTheory ProbabilityTheory

/-- Feinberg–Kasyanov–Zgurovsky, arXiv:1401.2168v2, Example 4.1,
p. 13 (unnumbered assertion): the concrete observation law is a stochastic
kernel and is setwise continuous on the literal action and state spaces. -/
theorem _root_.solution :
    IsMarkovKernel observationKernel ∧
      SetwiseContinuous (fun p : Action × State => observationKernel p) := by
  first
  | exact ⟨(FeinbergPOMDP.Setwise.example_4_1).1, (((FeinbergPOMDP.Setwise.example_4_1).2).2).1⟩
  | (intros; exact ⟨(FeinbergPOMDP.Setwise.example_4_1).1, (((FeinbergPOMDP.Setwise.example_4_1).2).2).1⟩)
  | (apply FeinbergPOMDP.Setwise.example_4_1 <;> first | assumption | infer_instance)

end FeinbergPOMDP.Setwise
