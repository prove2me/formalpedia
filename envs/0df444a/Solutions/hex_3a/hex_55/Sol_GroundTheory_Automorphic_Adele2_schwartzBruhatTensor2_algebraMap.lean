-- Prove2me | solution 1 for GroundTheory.Automorphic.Adele2.schwartzBruhatTensor2_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:20:46.876047+00:00
-- url     : https://prove2.me/submissions/2cb848ba-7f77-4b66-a59e-eb2537b0aef6

import Mathlib
import Definitions.hex_01.hex_be.Def_GroundTheory_AutomorphicForms_GL2_SummableNormIffAndTsumEqCoset2
import Definitions.hex_36.hex_e7.Def_GroundTheory_AutomorphicForms_GL2_ExistsForallAddEqOfMemFiniteSchwartzBruhat2
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Theorems.hex_a9.hex_6b.Thm_GroundTheory_Automorphic_Adele2_infPart_algebraMap
import Theorems.hex_fc.hex_8b.Thm_GroundTheory_Automorphic_Adele2_finPart_algebraMap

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
    (g : (Fin 2 → 𝔸ᶠ[K]) → ℂ) (ξ : Fin 2 → K) :
    schwartzBruhatTensor2 φ g (fun i ↦ algebraMap K 𝔸[K] (ξ i)) =
      φ (emb2 K ξ) * g (fun i ↦ algebraMap K 𝔸ᶠ[K] (ξ i)) := by
  rw [schwartzBruhatTensor2, infPart_algebraMap, finPart_algebraMap]
end GroundTheory.Automorphic.Adele2
