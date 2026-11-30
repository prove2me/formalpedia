-- Prove2me | solution 1 for GroundTheory.Automorphic.Adele2.integrable_schwartzBruhatTensor2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:30:11.920137+00:00
-- url     : https://prove2.me/submissions/6b41492f-29cb-4ed6-ae63-aaef4519ea20

import Mathlib
import Definitions.hex_01.hex_be.Def_GroundTheory_AutomorphicForms_GL2_SummableNormIffAndTsumEqCoset2
import Definitions.hex_36.hex_e7.Def_GroundTheory_AutomorphicForms_GL2_ExistsForallAddEqOfMemFiniteSchwartzBruhat2
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Theorems.hex_69.hex_72.Thm_GroundTheory_Automorphic_Adele2_measurePreserving_splitEquiv
import Theorems.hex_e4.hex_22.Thm_GroundTheory_Automorphic_Adele2_schwartzBruhatTensor2_eq
import Theorems.hex_10.hex_8a.Thm_GroundTheory_Automorphic_Adele2_integrable_of_mem_finiteSchwartzBruhat2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open GroundTheory.Global NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure Filter
  Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.Adele2
theorem _root_.solution (φ : 𝓢(Fin 2 → mixedSpace K, ℂ))
    {g : (Fin 2 → 𝔸ᶠ[K]) → ℂ} (hg : g ∈ finiteSchwartzBruhat2 K) :
    Integrable (schwartzBruhatTensor2 φ g) (adeleMeasure2 K) := by
  rw [schwartzBruhatTensor2_eq, measurePreserving_splitEquiv.integrable_comp_emb
    (splitEquiv K).measurableEmbedding]
  exact (φ.integrable (μ := mixedMeasure2 K)).mul_prod (integrable_of_mem_finiteSchwartzBruhat2 hg)
end GroundTheory.Automorphic.Adele2
