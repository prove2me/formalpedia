-- Prove2me | solution 1 for GroundTheory.Global.map_mul_left_finiteAdeleMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:00:26.321954+00:00
-- url     : https://prove2.me/submissions/ee834227-5071-4d87-85fd-956fda705a87

import Mathlib
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_cb.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_FiniteAdeleScaling
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Theorems.hex_a1.hex_f4.Thm_GroundTheory_Global_finiteAdeleMeasure_smul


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
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace IsDedekindDomain
  MeasureTheory Measure
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise Classical
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (b : (𝔸ᶠ[K])ˣ) :
    (finiteAdeleMeasure K).map (fun y ↦ (b : 𝔸ᶠ[K]) * y) =
      ((∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖((b⁻¹ : (𝔸ᶠ[K])ˣ) : 𝔸ᶠ[K]) v‖₊ : ℝ≥0) : ℝ≥0∞) •
        finiteAdeleMeasure K := by
  ext S hS
  rw [map_apply (continuous_const_mul _).measurable hS, Measure.smul_apply, smul_eq_mul,
    ← finiteAdeleMeasure_smul]
  congr 1
  exact Set.preimage_smul b S
end GroundTheory.Global
