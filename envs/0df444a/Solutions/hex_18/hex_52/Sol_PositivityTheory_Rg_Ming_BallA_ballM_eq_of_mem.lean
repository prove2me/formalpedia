-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.ballM_eq_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:59:00.472128+00:00
-- url     : https://prove2.me/submissions/bbf7a6e7-bc7d-4d19-90f9-b847c147ab5f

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
theorem _root_.solution {c : kˣ} {x x₀ : Matrix (Fin n) (Fin r) k} (hx : x ∈ ballM c x₀) :
    ballM c x = ballM c x₀ := by
  ext y
  constructor
  · intro hy i l
    have e : y i l - x₀ i l = (y i l - x i l) + (x i l - x₀ i l) := by ring
    rw [e]
    exact Valuation.map_add_le _ (hy i l) (hx i l)
  · intro hy i l
    have e : y i l - x i l = (y i l - x₀ i l) - (x i l - x₀ i l) := by ring
    rw [e]
    exact Valuation.map_sub_le _ (hy i l) (hx i l)
end PositivityTheory.Rg.Ming.BallA
