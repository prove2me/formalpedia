-- Prove2me | solution 1 for GlobalTheory.T.curvature_pullback_one_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:51:54.189557+00:00
-- url     : https://prove2.me/submissions/0cce2fc3-8f44-4e28-aabb-d15294d86f31

import Mathlib
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_1b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVectorStatement
import Theorems.hex_dc.hex_14.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_curv_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g n : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)} {j : Fl g → Pt E g → ℂ} {h : Pt E g → ℝ}, IsDatum B τ M j h → ∀ (β : Fin n → E) (a : Fin n → ℂ) {b : E}, b ∈ B → ∀ (S : Finset (Fin (1 + 1))) (G : (Fin g → ℂ) → Ext (n + n + g)), ContDiff ℝ ∞ G → ∀ (u : ℝ) (z : Fin g → ℂ), curv τ h ![∑ i, a i • β i] b u (fun y => lamL S (pullFullL a (G y))) z = lamL S (pullFullL a (curv τ h β b u G z)) := by
  first | exact @GlobalTheory.TorsionForm.OneVec.CurvPull.curv_pull | exact GlobalTheory.TorsionForm.OneVec.CurvPull.curv_pull | (intros; apply GlobalTheory.TorsionForm.OneVec.CurvPull.curv_pull <;> assumption)
end _root_.GlobalTheory.T
