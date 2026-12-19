-- Prove2me | Definitions.hex_3e.hex_4c.Def_CVQKD_TraceClass_LocalAction
-- name    : CVQKD_TraceClass_LocalAction
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:53.748491+00:00
-- url     : https://prove2.me/theorems/3e4c3bab-6ed4-505c-b6dc-f1b128083094
-- title:
--   CVQKD definitions for TraceClass / LocalAction
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.LocalAction` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `block_localCross`, `localCross`, `localCross_comp`, `localCross_positive`, `marginal_localCross` (5 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.LocalAction` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/LocalAction.lean#L11-L63

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap Matrix
variable {I L F : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Two finite-register matrices act on an arbitrary trace-class extension. -/
def localCross (A B : Matrix L I ℂ) : TC (Blocks I F) →ₗ[ℂ] TC (Blocks L F) :=
  crossMap (liftMatrix A) (liftMatrix B)

theorem block_localCross (A B : Matrix L I ℂ) (T : TC (Blocks I F)) (l m : L) :
    block (localCross A B T) l m =
      ∑ a, ∑ b, (A l a * conj (B m b)) • block T a b := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro f
  change (liftMatrix A (T.val ((liftMatrix B).adjoint (insert m f)))) l = _
  rw [liftMatrix_adjoint, liftMatrix_insert]
  simp only [map_sum, map_smul, liftMatrix_apply, Matrix.conjTranspose_apply,
    Submodule.coe_sum, Submodule.coe_smul, _root_.sum_apply, _root_.smul_apply,
    block_apply, blocks_sum_apply, PiLp.smul_apply, Finset.smul_sum, smul_smul, RCLike.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [mul_comm]

theorem marginal_localCross (A B : Matrix L I ℂ) (T : TC (Blocks I F)) :
    marginal (localCross A B T) = A * marginal T * Bᴴ := by
  ext l m
  rw [marginal_apply, block_localCross]
  simp only [map_sum, map_smul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    marginal_apply, smul_eq_mul, Finset.sum_mul, RCLike.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem localCross_positive (A : Matrix L I ℂ) (T : TC (Blocks I F)) (hT : T.val.IsPositive) :
    (localCross A A T).val.IsPositive := hT.conj_adjoint (liftMatrix A)

theorem localCross_comp {O : Type*} [Fintype O]
    (A B : Matrix L I ℂ) (C D : Matrix I O ℂ) (T : TC (Blocks O F)) :
    localCross A B (localCross C D T) = localCross (A * C) (B * D) T := by
  apply Subtype.ext
  change liftMatrix A ∘L (liftMatrix C ∘L T.val ∘L (liftMatrix D).adjoint) ∘L (liftMatrix B).adjoint =
    liftMatrix (A * C) ∘L T.val ∘L (liftMatrix (B * D)).adjoint
  rw [liftMatrix_mul, liftMatrix_mul, adjoint_comp]
  simp only [ContinuousLinearMap.comp_assoc]

end CVQKD.TraceClass


