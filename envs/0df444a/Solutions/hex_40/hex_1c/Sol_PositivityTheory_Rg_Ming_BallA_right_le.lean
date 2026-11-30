-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.right_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:14:15.148279+00:00
-- url     : https://prove2.me/submissions/34554703-e1c6-4070-9225-23a4ca2a9870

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
theorem _root_.solution {m p q : ℕ} (y : Matrix (Fin m) (Fin p) k) (g : Matrix (Fin p) (Fin q) k)
    {γ : ValueGroupWithZero k} (hy : ∀ i j, valuation k (y i j) ≤ γ) (hg : ∀ i j, valuation k (g i j) ≤ 1) :
    ∀ i j, valuation k ((y * g) i j) ≤ γ := by
  intro i j
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun l _ => ?_
  rw [map_mul]
  calc _ ≤ γ * 1 := mul_le_mul' (hy i l) (hg l j)
    _ = γ := mul_one γ
end PositivityTheory.Rg.Ming.BallA
