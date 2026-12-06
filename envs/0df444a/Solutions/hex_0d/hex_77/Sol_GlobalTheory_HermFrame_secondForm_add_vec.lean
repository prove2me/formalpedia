-- Prove2me | solution 1 for GlobalTheory.HermFrame.secondForm_add_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:57:48.923116+00:00
-- url     : https://prove2.me/submissions/1de2a518-9234-4ce6-80eb-25236451c6e6

import Mathlib
import Definitions.hex_2b.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HermitianCurvatureForms
import Definitions.hex_80.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovariantSecondFundamentalForm
import Definitions.hex_35.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiagValExtTraceNonneg
import Definitions.hex_05.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtTraceNonnegOfPosFrame
import Theorems.hex_5c.hex_f4.Thm_GlobalTheory_HermFrame_conn_add_vec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology
open scoped ComplexOrder ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianCurvatureForms
noncomputable section
open GlobalTheory GlobalTheory.HermFrame
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] {m l : Type} [Fintype m] [Fintype l] [DecidableEq m] [DecidableEq l]
namespace GlobalTheory.HermFrame
theorem _root_.solution (H : V → Matrix (m ⊕ l) (m ⊕ l) ℂ) (z ξ ξ' : V) :
    secondForm H z (ξ + ξ') = secondForm H z ξ + secondForm H z ξ' := by
  rw [secondForm_eq, secondForm_eq, secondForm_eq, conn_add_vec]; rfl
end GlobalTheory.HermFrame
