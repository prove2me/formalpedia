-- Prove2me | solution 1 for GroundTheory.Automorphic.Adele2.rightTranslate_mem_schwartzBruhat2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:41:03.314181+00:00
-- url     : https://prove2.me/submissions/8e1ffda6-5ba8-4d83-80b4-f212681b12d9

import Mathlib
import Definitions.hex_01.hex_be.Def_GroundTheory_AutomorphicForms_GL2_SummableNormIffAndTsumEqCoset2
import Definitions.hex_36.hex_e7.Def_GroundTheory_AutomorphicForms_GL2_ExistsForallAddEqOfMemFiniteSchwartzBruhat2
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_99.hex_0f.Def_GroundTheory_GlobalFields_TateThesis_AdelePoisson
import Definitions.hex_04.hex_a6.Def_GroundTheory_AutomorphicForms_GL2_AdelicFourier2TensorCosetIndicatorAlgebraMap
import Theorems.hex_8c.hex_f3.Thm_GroundTheory_Automorphic_Adele2_schwartzBruhatTensor2_mem
import Theorems.hex_3f.hex_aa.Thm_GroundTheory_Automorphic_Adele2_rightTranslate_add
import Theorems.hex_73.hex_a3.Thm_GroundTheory_Automorphic_Adele2_rightTranslate_smul
import Theorems.hex_69.hex_0a.Thm_GroundTheory_Automorphic_Adele2_rightTranslate_schwartzBruhatTensor2
import Theorems.hex_e9.hex_0b.Thm_GroundTheory_Automorphic_Adele2_comp_vecMul_mem_finiteSchwartzBruhat2
import Theorems.hex_94.hex_6c.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_smul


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
theorem _root_.solution (g : GL (Fin 2) 𝔸[K]) {F : (Fin 2 → 𝔸[K]) → ℂ}
    (hF : F ∈ schwartzBruhat2 K) : rightTranslate g F ∈ schwartzBruhat2 K := by
  induction hF using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨φ, h, hh, rfl⟩ := hG
    rw [rightTranslate_schwartzBruhatTensor2]
    exact schwartzBruhatTensor2_mem _ (comp_vecMul_mem_finiteSchwartzBruhat2 _ hh)
  | zero => exact zero_mem _
  | add G H _ _ ihG ihH => rw [rightTranslate_add]; exact add_mem ihG ihH
  | smul a G _ ih => rw [rightTranslate_smul]; exact Submodule.smul_mem _ a ih
end GroundTheory.Automorphic.Adele2
