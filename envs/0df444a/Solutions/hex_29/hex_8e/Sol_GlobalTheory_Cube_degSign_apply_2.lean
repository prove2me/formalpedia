-- Prove2me | solution 2 for GlobalTheory.Cube.degSign_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:40:55.111471+00:00
-- url     : https://prove2.me/submissions/01a7d541-de6c-44ca-9f3c-e33eec2ec871

import Mathlib
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RangeRestrictCompSubtypeOfOrthogonalOfNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits HomologicalComplex TensorProduct
universe v u
open GlobalTheory
open GlobalTheory.Cube
variable {ι : Type} {R : Type u} [Ring R]
theorem solution (A : Cube.{v} ι R) (x : ∀ s, A.obj s) (s : Finset ι) :
    degSign A x s = (-1 : ℤ) ^ s.card • x s := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
