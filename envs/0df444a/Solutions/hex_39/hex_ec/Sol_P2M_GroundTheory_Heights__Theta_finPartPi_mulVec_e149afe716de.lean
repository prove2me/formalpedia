-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_finPartPi_mulVec_e149afe716de
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:54:46.888575+00:00
-- url     : https://prove2.me/submissions/38c28c5a-a0f0-42b2-a1fe-729340c306ce

import Mathlib
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_8a.hex_07.Def_GroundTheory_HeightsAndTheta_Theta_AdelicFourierCoord
import Theorems.hex_02.hex_a9.Thm_P2M_GroundTheory_Heights__Theta_finPartPi_eq_adeleFinHom_c9ad8bf9b229
import Theorems.hex_09.hex_6f.Thm_P2M_GroundTheory_Heights__Theta_adeleFinHom_algebraMap_85dc2f924cda
import Theorems.hex_4a.hex_63.Thm_P2M_GroundTheory_Heights__Theta_map_mulVec_eq_086f9a925f74
import Theorems.hex_4c.hex_be.Thm_P2M_GroundTheory_Heights__Theta_mulVecHomeomorph_apply_bfa727cfb041

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix NumberField NumberField.mixedEmbedding
  IsDedekindDomain MeasureTheory Measure Matrix
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
noncomputable section
set_option synthInstance.maxSize 1000
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι κ : Type*} [Fintype ι] [Fintype κ]
variable [DecidableEq ι] [DecidableEq κ]
variable (M : Matrix κ ι K) (N : Matrix ι κ K)
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution (hNM : N * M = 1) (hMN : M * N = 1) (x : ι → 𝔸[K]) :
    finPartPi (M.map (algebraMap K 𝔸[K]) *ᵥ x) =
      mulVecHomeomorph M N 𝔸ᶠ[K] hNM hMN (finPartPi x) := by
  have h : (⇑adeleFinHom ∘ ⇑(algebraMap K 𝔸[K])) = algebraMap K 𝔸ᶠ[K] :=
    funext adeleFinHom_algebraMap
  rw [finPartPi_eq_adeleFinHom, finPartPi_eq_adeleFinHom, map_mulVec_eq, Matrix.map_map, h,
    mulVecHomeomorph_apply]
end GroundTheory.Heights₂.Theta
