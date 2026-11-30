-- Prove2me | solution 1 for GlobalTheory.T.superconnection_fibre_gauge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:45:33.973721+00:00
-- url     : https://prove2.me/submissions/debf8cc9-9b88-48e9-b49a-97787a4fdc7a

import Mathlib
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGauge
import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_f3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGaugeStatement
import Theorems.hex_a7.hex_b0.Thm_GlobalTheory_TorsionForm_FibreSq_superconn_sq_fibre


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
theorem _root_.solution : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (g n : ℕ) (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) (ρ : Pt E g → ℂ) (s : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → ContDiffOn ℝ ∞ ρ (cov B g) → ContDiffOn ℝ ∞ s (cov B g) → ∀ b ∈ B, (∀ y, ρ (b, y) = 1) → ∀ z, superconn τ h β u (fun Q => ρ Q • superconn τ h β u s Q + commOp τ β u ρ Q (s Q)) (b, z) = superconn τ h β u (superconn τ h β u s) (b, z) := by
  first | exact @GlobalTheory.TorsionForm.FibreSq.superconn_sq_fibre | exact GlobalTheory.TorsionForm.FibreSq.superconn_sq_fibre | (intros; apply GlobalTheory.TorsionForm.FibreSq.superconn_sq_fibre <;> assumption)
end _root_.GlobalTheory.T
