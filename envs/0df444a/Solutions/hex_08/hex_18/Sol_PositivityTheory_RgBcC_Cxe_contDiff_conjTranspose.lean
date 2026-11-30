-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxe.contDiff_conjTranspose
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T09:51:23.341814+00:00
-- url     : https://prove2.me/submissions/1b666c3b-75b6-478f-b228-8d9ea3dfd5ce

import Definitions.hex_72.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffOnMatrixIff
import Definitions.hex_1c.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff Kronecker
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxe
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem solution : ContDiff ℝ ∞ (fun x : Matrix ι ι ℂ => xᴴ) := by
  let f : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ :=
    { toFun := fun x => xᴴ
      map_add' := fun x y => Matrix.conjTranspose_add x y
      map_smul' := fun c x => by
        ext i j
        simp [Matrix.conjTranspose_apply] }
  exact (LinearMap.toContinuousLinearMap f).contDiff

