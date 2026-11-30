-- Prove2me | solution 1 for GroundTheory.Global.valuation_le_of_mem_fractionalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:49:06.749545+00:00
-- url     : https://prove2.me/submissions/14990f5a-d0d3-4634-84bf-4b2da2a966be

import Mathlib
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.mixedEmbedding IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  MeasureTheory Measure Filter WithZero
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K))
    {J : FractionalIdeal (𝓞 K)⁰ K} {y : K} (hy : y ∈ J) :
    v.valuation K y ≤ exp (-FractionalIdeal.count K v J) := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [map_zero]; exact zero_le
  have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ y ≤ J :=
    FractionalIdeal.spanSingleton_le_iff_mem.mpr hy
  have hc := FractionalIdeal.count_mono K v
    ((FractionalIdeal.spanSingleton_ne_zero_iff).mpr hy0) hle
  rw [count_spanSingleton v hy0] at hc
  have hv0 : v.valuation K y ≠ 0 := by rwa [Ne, map_eq_zero]
  rw [← exp_log hv0, exp_le_exp]
  omega
end GroundTheory.Global
