-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.hasDerivAt_partialCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:48:36.706625+00:00
-- url     : https://prove2.me/submissions/0dc2a284-242e-4781-a916-4e0048042a10

import Mathlib
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_09.hex_57.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_rDeriv_smooth
import Theorems.hex_e8.hex_67.Thm_GroundTheory_Automorphic_FourierWhittaker_oneParam_add
import Theorems.hex_d6.hex_e2.Thm_GroundTheory_Automorphic_FourierWhittaker_oneParam_zero
import Theorems.hex_b6.hex_20.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_oneParam
import Theorems.hex_f0.hex_fe.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_hasDerivAt
import Theorems.hex_65.hex_a8.Thm_GroundTheory_Automorphic_FourierWhittaker_hasDerivAt_stepCoeff
import Theorems.hex_3b.hex_e7.Thm_GroundTheory_Automorphic_FourierWhittaker_partialWhittakerCoeff_continuous
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hϕ : IsUSmooth ϕ)
    (Y : archLie K n) (k : ℕ) (g : AdelicGLn.AdelicGL K n) :
    HasDerivAt (fun s => partialCoeff ϕ k (g * oneParam Y s)) (partialCoeff (rDeriv Y ϕ) k g) 0 := by
  unfold partialCoeff
  induction n - k generalizing g with
  | zero => exact hϕ.hasDerivAt Y g
  | succ m ih =>
    exact hasDerivAt_stepCoeff _ (partialWhittakerCoeff_continuous hϕ.continuous m)
      (partialWhittakerCoeff_continuous (hϕ.rDeriv_smooth Y).continuous m) (continuous_oneParam Y)
      (oneParam_add Y) (oneParam_zero Y) ih g
end GroundTheory.Automorphic.FourierWhittaker
