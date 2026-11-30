-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.BallA.indicator_mem_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:40:16.5003+00:00
-- url     : https://prove2.me/submissions/d5590dda-4e73-4cc6-b1cf-ab3b0fe5fdca

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_28.hex_e8.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_IsCompactSupport
import Theorems.hex_f5.hex_92.Thm_PositivityTheory_Rg_Ming_BallA_mem_ballM_self
import Theorems.hex_c8.hex_70.Thm_PositivityTheory_Rg_Ming_BallA_isOpen_ballM
import Theorems.hex_ba.hex_12.Thm_PositivityTheory_Rg_Ming_BallA_isCompact_ballM
import Theorems.hex_05.hex_d0.Thm_PositivityTheory_Rg_Ming_BallA_disj
import Theorems.hex_9c.hex_71.Thm_PositivityTheory_Rg_Ming_BallA_isClosed_ballM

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
theorem _root_.solution (c : kˣ) (x₀ : Matrix (Fin n) (Fin r) k) :
    (ballM c x₀).indicator (fun _ => (1 : ℂ)) ∈ SB (Matrix (Fin n) (Fin r) k) := by
  refine ⟨?_, ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro x
    by_cases hx : x ∈ ballM c x₀
    · refine ⟨ballM c x₀, isOpen_ballM c x₀, hx, fun x' hx' => ?_⟩
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
    · refine ⟨ballM c x, isOpen_ballM c x, mem_ballM_self c x, fun x' hx' => ?_⟩
      rw [Set.indicator_of_notMem (disj hx x' hx'), Set.indicator_of_notMem hx]
  · exact HasCompactSupport.intro' (isCompact_ballM c x₀) (isClosed_ballM c x₀)
      (fun x hx => Set.indicator_of_notMem hx _)
end PositivityTheory.Rg.Ming.BallA
