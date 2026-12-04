-- Prove2me | solution 1 for GroundTheory.Global.tsum_algebraMap_eq_tsum_adelicFourier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:38:56.86168+00:00
-- url     : https://prove2.me/submissions/265d7c14-a90d-4a9d-9b3d-c71ecd44bdc7

import Mathlib
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_25.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_TraceLatticePoisson
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Theorems.hex_5d.hex_1a.Thm_GroundTheory_Global_schwartzBruhat_le_span_cosetIndicator
import Theorems.hex_f9.hex_73.Thm_GroundTheory_Global_poisson_of_mem_span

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
theorem _root_.solution {F : 𝔸[K] → ℂ} (hF : F ∈ schwartzBruhat K) :
    ∑' ξ : K, F (algebraMap K 𝔸[K] ξ) = ∑' ξ : K, adelicFourier K F (algebraMap K 𝔸[K] ξ) :=
  (poisson_of_mem_span (schwartzBruhat_le_span_cosetIndicator hF)).2.2
end GroundTheory.Global
