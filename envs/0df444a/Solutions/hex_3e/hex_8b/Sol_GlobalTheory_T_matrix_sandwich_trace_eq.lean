-- Prove2me | solution 1 for GlobalTheory.T.matrix_sandwich_trace_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:47:16.1467+00:00
-- url     : https://prove2.me/submissions/2cbf4ce5-da43-4e10-84fe-fe04747b9180

import Mathlib
import Definitions.hex_a5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixSandwichTraceEq
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_ea.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixSandwichTraceEqStatement
import Theorems.hex_f1.hex_e0.Thm_GlobalTheory_trace_eq_of_intertwined_by_quasi_inverse


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDomain A] (h : ℕ) (μ : A) (F G X Y : Matrix (Fin h) (Fin h) A), μ ≠ 0 → G * F = μ • (1 : Matrix (Fin h) (Fin h) A) → F * X = Y * F → F * G = μ • (1 : Matrix (Fin h) (Fin h) A) ∧ X * G = G * Y ∧ Y.trace = X.trace := by
  first | exact @GlobalTheory.trace_eq_of_intertwined_by_quasi_inverse | exact GlobalTheory.trace_eq_of_intertwined_by_quasi_inverse | (intros; apply GlobalTheory.trace_eq_of_intertwined_by_quasi_inverse <;> assumption)
end _root_.GlobalTheory.T
