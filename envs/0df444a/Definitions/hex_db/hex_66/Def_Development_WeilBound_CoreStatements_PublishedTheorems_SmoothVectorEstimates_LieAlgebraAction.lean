-- Prove2me | Definitions.hex_db.hex_66.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LieAlgebraAction
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_LieAlgebraAction
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:22:24.003918+00:00
-- url     : https://prove2.me/theorems/db66c2ee-5848-5a0c-b8dd-046d046b42f8
-- title:
--   Lie Algebra Action
-- statement:
--   Definitions and structural lemmas for Lie Algebra Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/LieAlgebraAction.lean

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
namespace PositivityTheory.jumpWindows
namespace LieAlgebraAction
variable {ι : Type} [Fintype ι] {a : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
def lmL (A : LieI ι a) : LieI ι a →ₗ[ℝ] LieI ι a where
  toFun Z := Matrix.of.symm (Matrix.of A * Matrix.of Z)
  map_add' x y := by
    change Matrix.of.symm (Matrix.of A * (Matrix.of x + Matrix.of y)) = _
    rw [Matrix.mul_add]; rfl
  map_smul' c x := by
    change Matrix.of.symm (Matrix.of A * (c • Matrix.of x)) = _
    rw [Matrix.mul_smul]; rfl
def lmC : LieI ι a →ₗ[ℝ] (LieI ι a →L[ℝ] LieI ι a) where
  toFun A := LinearMap.toContinuousLinearMap (lmL A)
  map_add' A B := by
    ext1 Z
    change Matrix.of.symm ((Matrix.of A + Matrix.of B) * Matrix.of Z) = _
    rw [Matrix.add_mul]; rfl
  map_smul' c A := by
    ext1 Z
    change Matrix.of.symm ((c • Matrix.of A) * Matrix.of Z) = _
    rw [Matrix.smul_mul]; rfl
def lm : LieI ι a →L[ℝ] (LieI ι a →L[ℝ] LieI ι a) := LinearMap.toContinuousLinearMap lmC
def invL (M : LieI ι a) : LieI ι a := Matrix.of.symm (Matrix.of M)⁻¹
end LieAlgebraAction
end PositivityTheory.jumpWindows
end


