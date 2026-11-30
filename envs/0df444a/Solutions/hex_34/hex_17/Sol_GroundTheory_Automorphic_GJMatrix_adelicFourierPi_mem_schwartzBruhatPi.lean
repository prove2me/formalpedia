-- Prove2me | solution 1 for GroundTheory.Automorphic.GJMatrix.adelicFourierPi_mem_schwartzBruhatPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:15:53.28413+00:00
-- url     : https://prove2.me/submissions/3f431b02-bfa3-4d2d-9234-1de96dc64fdd

import Mathlib
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_3f.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixInfinite
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Theorems.hex_41.hex_80.Thm_GroundTheory_Automorphic_GJMatrix_schwartzBruhatTensorPi_mem
import Theorems.hex_10.hex_eb.Thm_GroundTheory_Automorphic_GJMatrix_integrable_of_mem_schwartzBruhatPi
import Theorems.hex_23.hex_5b.Thm_GroundTheory_Automorphic_GJMatrix_adelicFourierPi_add
import Theorems.hex_c8.hex_41.Thm_GroundTheory_Automorphic_GJMatrix_adelicFourierPi_smul
import Theorems.hex_af.hex_fb.Thm_GroundTheory_Automorphic_GJMatrix_adelicFourierPi_zero
import Theorems.hex_02.hex_f0.Thm_GroundTheory_Automorphic_GJMatrix_adelicFourierPi_schwartzBruhatTensorPi
import Theorems.hex_37.hex_f4.Thm_GroundTheory_Automorphic_GJMatrix_finiteFourierPi_mem
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField NumberField.mixedEmbedding IsDedekindDomain MeasureTheory Measure
  Filter
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap FourierTransform Real Classical
  nonZeroDivisors
set_option synthInstance.maxSize 1000
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.GJMatrix
theorem _root_.solution {F : (ι → 𝔸[K]) → ℂ}
    (hF : F ∈ schwartzBruhatPi K ι) : adelicFourierPi K F ∈ schwartzBruhatPi K ι := by
  induction hF using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨φ, g, hg, rfl⟩ := hG
    rw [adelicFourierPi_schwartzBruhatTensorPi]
    exact schwartzBruhatTensorPi_mem _ (finiteFourierPi_mem hg)
  | zero => rw [adelicFourierPi_zero]; exact zero_mem _
  | add G H hG hH ihG ihH =>
    rw [adelicFourierPi_add (integrable_of_mem_schwartzBruhatPi hG)
      (integrable_of_mem_schwartzBruhatPi hH)]
    exact add_mem ihG ihH
  | smul c G _ ih =>
    rw [adelicFourierPi_smul]
    exact Submodule.smul_mem _ c ih
end GroundTheory.Automorphic.GJMatrix
