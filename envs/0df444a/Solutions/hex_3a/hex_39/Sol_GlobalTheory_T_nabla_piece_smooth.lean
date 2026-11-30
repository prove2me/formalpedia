-- Prove2me | solution 1 for GlobalTheory.T.nabla_piece_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:44:19.13679+00:00
-- url     : https://prove2.me/submissions/47d0a745-76d4-4940-b59a-e7e7e05d33da

import Mathlib
import Definitions.hex_bc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaPieceSmooth
import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_fd.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaPieceSmoothStatement
import Theorems.hex_18.hex_8f.Thm_GlobalTheory_TorsionForm_Pullback_PieceSmooth_nabPiece_contDiffOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (s : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → ContDiffOn ℝ ∞ s (cov B g) → ∀ (i : Fin n) (v : E), ContDiffOn ℝ ∞ (fun Q => nabPiece τ h s Q i v) (cov B g) := by
  first | exact @GlobalTheory.TorsionForm.Pullback.PieceSmooth.nabPiece_contDiffOn | exact GlobalTheory.TorsionForm.Pullback.PieceSmooth.nabPiece_contDiffOn | (intros; apply GlobalTheory.TorsionForm.Pullback.PieceSmooth.nabPiece_contDiffOn <;> assumption)
end _root_.GlobalTheory.T
