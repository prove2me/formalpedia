-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.partialWhittakerCoeff_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:47:02.843784+00:00
-- url     : https://prove2.me/submissions/c5f88f73-f0f6-4dca-ae16-65c28b8ef8fd

import Mathlib
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction
import Theorems.hex_cd.hex_f0.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_stepCoeff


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
theorem _root_.solution {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hϕ : Continuous ϕ) (m : ℕ) :
    Continuous (partialWhittakerCoeff ϕ m) := by
  induction m with
  | zero => exact hϕ
  | succ m ih => exact continuous_stepCoeff _ ih
end GroundTheory.Automorphic.FourierWhittaker
