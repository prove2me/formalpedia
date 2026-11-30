-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.superconn_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:23.056164+00:00
-- url     : https://prove2.me/submissions/598a31a5-e44a-4966-bfcb-1721f0ff0286

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar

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
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ)
variable (s : Pt E g → Ext (n + n + g)) (Q : Pt E g)
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution (β : Fin n → E) (u : ℝ) {s t : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hst : s =ᶠ[𝓝 P] t) : superconn τ h β u s P = superconn τ h β u t P := by
  simp only [superconn, nablaE, dbarV, dbarAdj, pointDifference, d10, d01, hst.fderiv_eq, hst.eq_of_nhds]
end GlobalTheory.TorsionForm.Pullback
