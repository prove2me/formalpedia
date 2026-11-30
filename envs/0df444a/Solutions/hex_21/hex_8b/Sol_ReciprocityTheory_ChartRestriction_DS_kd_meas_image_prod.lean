-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.kd_meas_image_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:31:19.910086+00:00
-- url     : https://prove2.me/submissions/69bbcb8d-33a4-4b4c-a90d-0d49132cc882

import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_40.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_DensOn
import Definitions.hex_eb.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensB
import Definitions.hex_0e.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensC
import Definitions.hex_60.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KdMeasImageProd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {E₁ E₂ X : Type*} [TopologicalSpace E₁] [PolishSpace E₁] [MeasurableSpace E₁]
    [BorelSpace E₁] [TopologicalSpace E₂] [PolishSpace E₂] [MeasurableSpace E₂] [BorelSpace E₂]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {f : E₁ × E₂ → X}
    {B : Set (E₁ × E₂)} (hB : MeasurableSet B) (hf : ContinuousOn f B) (hi : Set.InjOn f B) :
    MeasurableSet (f '' B) :=
  hB.image_of_continuousOn_injOn hf hi
end ReciprocityTheory.ChartRestriction.DS
