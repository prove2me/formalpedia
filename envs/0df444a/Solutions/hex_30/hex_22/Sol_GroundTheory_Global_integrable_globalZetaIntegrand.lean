-- Prove2me | solution 1 for GroundTheory.Global.integrable_globalZetaIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:55:45.20707+00:00
-- url     : https://prove2.me/submissions/a750d0dd-e022-48e9-9f58-5c499650e2e5

import Mathlib
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_f7.hex_af.Def_GroundTheory_GlobalFields_TateThesis_GlobalZeta
import Theorems.hex_1c.hex_e4.Thm_GroundTheory_Global_continuous_of_mem_schwartzBruhat
import Theorems.hex_17.hex_7e.Thm_GroundTheory_Global_integrable_norm_mul_rpow
import Theorems.hex_89.hex_02.Thm_GroundTheory_Global_continuous_zetaIntegrand
import Theorems.hex_8e.hex_c7.Thm_GroundTheory_Global_norm_zetaIntegrand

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
theorem _root_.solution {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K)
    (χ : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun x : IdeleGroup K ↦ F x * (χ.toIdele x : ℂ) * ((ideleModule K x : ℝ) : ℂ) ^ s)
      (ideleMeasure K) := by
  refine (integrable_norm_mul_rpow hF hs).mono'
    (continuous_zetaIntegrand (continuous_of_mem_schwartzBruhat hF) χ s).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [norm_zetaIntegrand]
end GroundTheory.Global
