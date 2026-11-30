-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.PieceSmooth.nabPiece_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:11:49.236117+00:00
-- url     : https://prove2.me/submissions/07f721ac-e471-4986-8650-9e7b74cd0c29

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftSmoothStatement
import Definitions.hex_05.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmoothStatement
import Definitions.hex_bc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaPieceSmooth
import Theorems.hex_a6.hex_2c.Thm_GlobalTheory_TorsionForm_Pullback_PieceSmooth_wedge_contDiffOn
import Theorems.hex_72.hex_88.Thm_GlobalTheory_TorsionForm_Pullback_PieceSmooth_d10_contDiffOn
import Theorems.hex_c6.hex_34.Thm_GlobalTheory_TorsionForm_Pullback_PieceSmooth_d01_contDiffOn
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_80.hex_80.Thm_GlobalTheory_T_connection_form_smooth
import Theorems.hex_e6.hex_52.Thm_GlobalTheory_T_horizontal_lift_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.PieceSmooth
namespace GlobalTheory.TorsionForm.Pullback.PieceSmooth
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (s : Pt E g → Ext (n + n + g)), IsPeriodMap B τ → ContDiffOn ℝ ∞ h (cov B g) → (∀ P ∈ cov B g, 0 < h P) → ContDiffOn ℝ ∞ s (cov B g) → ∀ (i : Fin n) (v : E), ContDiffOn ℝ ∞ (fun Q => nabPiece τ h s Q i v) (cov B g) := by
  intro E _ _ _ g n B τ h s hτ hh hpos hs i v
  have hU : IsOpen (cov B g) := hτ.1.prod isOpen_univ
  have hhor : ContDiffOn ℝ ∞ (fun Q : Pt E g => hor τ Q v) (cov B g) := GlobalTheory.T.horizontal_lift_smooth B τ hτ v
  have hcon : ContDiffOn ℝ ∞ (fun Q : Pt E g => connForm τ Q.1 v (s Q)) (cov B g) :=
    GlobalTheory.T.connection_form_smooth B τ s hτ hs v
  have hlog : ContDiffOn ℝ ∞ (fun Q => (Real.log (h Q) : ℂ)) (cov B g) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hh.log fun P hP => (hpos P hP).ne')
  have hHol : ContDiffOn ℝ ∞ (fun Q => nabHol τ h s Q v) (cov B g) := by
    unfold nabHol pointDifference
    exact (d10_contDiffOn hU hs hhor).add ((d10_contDiffOn hU hlog hhor).smul hs)
  have hAnti : ContDiffOn ℝ ∞ (fun Q => nabAnti τ s Q v) (cov B g) := by
    unfold nabAnti
    exact (d01_contDiffOn hU hs hhor).add hcon
  unfold nabPiece
  exact (wedge_contDiffOn _ hHol).add (wedge_contDiffOn _ hAnti)
end GlobalTheory.TorsionForm.Pullback.PieceSmooth
