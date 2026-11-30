-- Prove2me | solution 1 for GroundTheory.Global.continuous_norm_mul_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:49:10.223519+00:00
-- url     : https://prove2.me/submissions/f57db923-ebff-41fc-ada2-45eb716c5f59

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta
import Theorems.hex_ed.hex_9e.Thm_GroundTheory_Global_continuous_ideleModule_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding Metric
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap nonZeroDivisors Classical
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace GroundTheory.Global
theorem _root_.solution {F : 𝔸[K] → ℂ} (hF : Continuous F) {σ : ℝ} (hσ : 0 ≤ σ) :
    Continuous fun x : IdeleGroup K ↦ ‖F x‖ * (ideleModule K x : ℝ) ^ σ :=
  (hF.comp Units.continuous_val).norm.mul
    (continuous_ideleModule_val.rpow_const fun _ ↦ Or.inr hσ)
end GroundTheory.Global
