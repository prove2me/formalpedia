-- Prove2me | solution 2 for GroundTheory.Automorphic.FourierWhittaker.vecMul_scalar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:14.867488+00:00
-- url     : https://prove2.me/submissions/c698ec80-989c-49d1-9cbe-7d614142c705

import Mathlib
import Definitions.hex_07.hex_52.Def_GroundTheory_AutomorphicForms_FourierWhittaker_Smooth
import Definitions.hex_f3.hex_0c.Def_GroundTheory_AutomorphicForms_FourierWhittaker_PartialCoeffBlockGLEqOfVecMulEq
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul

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
theorem solution {k : ℕ} (ξ : Fin k → K) (u : K) :
    Matrix.vecMul ξ (Matrix.scalar (Fin k) u) = u • ξ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
