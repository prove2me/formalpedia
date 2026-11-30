-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.isCompact_cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:17.286207+00:00
-- url     : https://prove2.me/submissions/d667f44c-5158-4242-a041-10b4ede68f74

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.BallA
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n r : ℕ}
namespace PositivityTheory.Rg.Ming.BallA
theorem _root_.solution (a : k) (γ : ValueGroupWithZero k) :
    IsCompact {y : k | valuation k (y - a) ≤ γ} := by
  have h := (IsNonarchimedeanLocalField.isCompact_closedBall k γ).image (continuous_add_const a)
  convert h using 1
  ext y
  constructor
  · intro hy
    exact ⟨y - a, hy, sub_add_cancel y a⟩
  · rintro ⟨x, hx, rfl⟩
    show valuation k (x + a - a) ≤ γ
    rw [add_sub_cancel_right]
    exact hx
end PositivityTheory.Rg.Ming.BallA
