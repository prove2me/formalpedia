-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.GermX.integrable_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:51:01.163036+00:00
-- url     : https://prove2.me/submissions/bda7f1cd-5e8a-45c6-b6dc-25d20e7238b8

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM
import Theorems.hex_5a.hex_61.Thm_PositivityTheory_Rg_Ming_GermX_measurableSet_ballM
import Theorems.hex_1f.hex_69.Thm_PositivityTheory_Rg_Ming_GermX_volM_ballM_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open scoped Topology Pointwise
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n r : ℕ}
namespace PositivityTheory.Rg.Ming.GermX
theorem _root_.solution [MeasurableSpace k] [BorelSpace k] (ν : Measure k) (hν : IsUnitVol ν) (c : kˣ)
    (x₀ : Matrix (Fin n) (Fin r) k) :
    Integrable ((ballM c x₀).indicator (fun _ => (1 : ℂ))) (volM ν (Fin n) (Fin r)) := by
  have hfin : volM ν (Fin n) (Fin r) (ballM c x₀) ≠ ⊤ := by
    intro h
    exact volM_ballM_ne_zero ν hν c x₀ (by rw [h]; rfl)
  exact (integrable_indicator_iff (measurableSet_ballM c x₀)).2 (integrableOn_const hfin)
end PositivityTheory.Rg.Ming.GermX
