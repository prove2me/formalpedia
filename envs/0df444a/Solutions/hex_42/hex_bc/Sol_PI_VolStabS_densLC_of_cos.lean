-- Prove2me | solution 1 for PI.VolStabS.densLC_of_cos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:03:51.955249+00:00
-- url     : https://prove2.me/submissions/5a464cf9-cba5-4b50-b19f-e923cbb2a629

import Mathlib
import Definitions.hex_3c.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVGen
import Definitions.hex_11.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVCos
import Theorems.hex_22.hex_73.Thm_PI_VolStabS_densLC_of_cosB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open MeasureTheory Topology Set Filter
variable {V X Y : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [MeasurableSpace V] [OpensMeasurableSpace V]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
  {μ : Measure V} {f : V → Y} {ι : X → Y} {ν : Measure X}
namespace PI.VolStabS
theorem _root_.solution [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν] (U : Set V)
    (hNA : HasCOSub V) (h : DensCos μ f ι ν U) : DensOn (IsLCcOn U) μ f ι ν := by
  refine densLC_of_cosB U (fun _ => True) (fun N hN => ?_) (fun x hx => ?_)
  · obtain ⟨Λ, ho, hc, hs⟩ := hNA N hN
    exact ⟨Λ, trivial, ho, hc, hs⟩
  · obtain ⟨N, hN, hd⟩ := h x hx
    exact ⟨N, hN, fun y hy Λ _ ho hc hs => hd y hy Λ ho hc hs⟩
end PI.VolStabS
