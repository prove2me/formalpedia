-- Prove2me | solution 1 for GlobalTheory.SuperconnDiff.superconn_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:37:45.126917+00:00
-- url     : https://prove2.me/submissions/f196c77b-d257-4dee-aad7-2e2fbfdf161c

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Theorems.hex_5a.hex_ae.Thm_GlobalTheory_SuperconnDiff_superconn_at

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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SuperconnDiff
namespace GlobalTheory.SuperconnDiff
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {g m : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    {M : Submodule ℤ (Fl g)} {j : Fl g → Pt E g → ℂ} {h : Pt E g → ℝ}, IsDatum B τ M j h →
    ∀ (β : Fin m → E) {b : E}, b ∈ B → ∀ (G : (Fin g → ℂ) → Ext (m + m + g)), ContDiff ℝ ∞ G →
    ∀ (u : ℝ) (z : Fin g → ℂ), DifferentiableAt ℝ (superconn τ h β u fun P => G P.2) (b, z) :=
  fun hD β _ hb G hG u z => superconn_at hD β hb (fun P => G P.2) (hG.comp contDiff_snd) u z
end GlobalTheory.SuperconnDiff
