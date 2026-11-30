-- Prove2me | solution 1 for PI.VolStabS.integrable_cos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:35:23.33416+00:00
-- url     : https://prove2.me/submissions/9b461004-dd2b-47f2-be84-982ab5bf35be

import Mathlib
import Definitions.hex_3c.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVGen
import Definitions.hex_11.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVCos
import Theorems.hex_33.hex_d2.Thm_PI_VolStabS_isCompact_cos
import Theorems.hex_e3.hex_a3.Thm_PI_VolStabS_HasDens_sub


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
theorem _root_.solution [IsFiniteMeasureOnCompacts μ] (Λ : AddSubgroup V)
    (hΛo : IsOpen (Λ : Set V)) (hΛc : IsCompact (Λ : Set V)) (y : V) :
    Integrable ({z | z - y ∈ Λ}.indicator fun _ => (1 : ℝ)) μ := by
  have hm : MeasurableSet {z : V | z - y ∈ Λ} :=
    (hΛo.preimage (continuous_id.sub continuous_const)).measurableSet
  rw [integrable_indicator_iff hm]
  exact integrableOn_const (isCompact_cos Λ hΛc y).measure_lt_top.ne
end PI.VolStabS
