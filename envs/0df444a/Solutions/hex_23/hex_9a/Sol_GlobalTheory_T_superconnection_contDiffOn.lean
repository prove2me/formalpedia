-- Prove2me | solution 1 for GlobalTheory.T.superconnection_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:31:09.933767+00:00
-- url     : https://prove2.me/submissions/fac92350-4f57-451a-8449-e304806b0f40

import Mathlib
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOn
import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_5c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOnStatement
import Theorems.hex_0b.hex_ce.Thm_GlobalTheory_TorsionForm_SuperconnSmooth_superconn_contDiffOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (g n : ℕ) (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) (s : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → ContDiffOn ℝ ∞ s (cov B g) → ContDiffOn ℝ ∞ (superconn τ h β u s) (cov B g) := by
  first | exact @GlobalTheory.TorsionForm.SuperconnSmooth.superconn_contDiffOn | exact GlobalTheory.TorsionForm.SuperconnSmooth.superconn_contDiffOn | (intros; apply GlobalTheory.TorsionForm.SuperconnSmooth.superconn_contDiffOn <;> assumption)
end _root_.GlobalTheory.T
