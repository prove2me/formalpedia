-- Prove2me | solution 1 for GlobalTheory.T.superconn_fibre_agreement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:31:38.67894+00:00
-- url     : https://prove2.me/submissions/f50e88ef-b75e-4b64-a4ff-f0978451331d

import Mathlib
import Definitions.hex_83.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFibreAgreement
import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_2b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnFibreAgreementStatement
import Theorems.hex_f1.hex_8c.Thm_GlobalTheory_FlatSmooth_main
import Theorems.hex_71.hex_95.Thm_GlobalTheory_TorsionForm_Fibrewise_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E) (u : ℝ) (s s' : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → ContDiffOn ℝ ∞ s (cov B g) → ContDiffOn ℝ ∞ s' (cov B g) → ∀ b ∈ B, (∀ z, s (b, z) = s' (b, z)) → ∀ z, superconn τ h β u (superconn τ h β u s) (b, z) = superconn τ h β u (superconn τ h β u s') (b, z) := by
  first | exact @GlobalTheory.TorsionForm.Fibrewise.main | exact GlobalTheory.TorsionForm.Fibrewise.main | (intros; apply GlobalTheory.TorsionForm.Fibrewise.main <;> assumption)
end _root_.GlobalTheory.T
