-- Prove2me | solution 1 for GroundTheory.Automorphic.FourierWhittaker.continuous_partialCoeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:48:32.983703+00:00
-- url     : https://prove2.me/submissions/6bd77355-699c-4c64-8c59-4f59393aa4fd

import Mathlib
import Definitions.hex_da.hex_0b.Def_GroundTheory_AutomorphicForms_FourierWhittaker_AdelicCharPairTorusPtSingle
import Definitions.hex_3e.hex_47.Def_GroundTheory_AutomorphicForms_FourierWhittaker_UMatColXEqFromBlocks
import Definitions.hex_f0.hex_f4.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffDiagonalBlockGLEqVecCoeff
import Theorems.hex_cd.hex_f0.Thm_GroundTheory_Automorphic_FourierWhittaker_continuous_stepCoeff
import Theorems.hex_6b.hex_ba.Thm_GroundTheory_Automorphic_AutomorphicForm_UEnv_induction


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.FourierWhittaker
set_option linter.unusedSectionVars false
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {n : ℕ}
namespace GroundTheory.Automorphic.FourierWhittaker
theorem _root_.solution {ϕ : AdelicGLn.AdelicGL K n → ℂ} (hϕ : Continuous ϕ) (k : ℕ) :
    Continuous (partialCoeff ϕ k) := by
  unfold partialCoeff
  induction n - k with
  | zero => exact hϕ
  | succ m ih => exact continuous_stepCoeff _ ih
end GroundTheory.Automorphic.FourierWhittaker
