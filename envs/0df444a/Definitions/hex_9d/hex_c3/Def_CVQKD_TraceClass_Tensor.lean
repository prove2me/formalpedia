-- Prove2me | Definitions.hex_9d.hex_c3.Def_CVQKD_TraceClass_Tensor
-- name    : CVQKD_TraceClass_Tensor
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:38.010618+00:00
-- url     : https://prove2.me/theorems/9dc3f581-dff8-501b-a151-40b65d86c4e1
-- title:
--   CVQKD definitions for TraceClass / Tensor
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.TraceClass.Tensor` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `block_tensorTC`, `localCross_tensorTC`, `marginal_tensorTC`, `tensorTC`, `tensorTC_one_positive`, `tensorTC_positive`, `tensorTC_zero` (7 declarations in total).
--
--   Mathematically, these definitions belong to the Hermitian trace-class operators, positive cones, trace functionals, and trace-norm bridges layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.TraceClass.Tensor` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/TraceClass/Tensor.lean#L11-L64

import Definitions.hex_af.hex_b4.Def_CVQKD_TraceClass_Basic
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_a4.hex_eb.Def_CVQKD_TraceClass_Choi
import Definitions.hex_3e.hex_4c.Def_CVQKD_TraceClass_LocalAction
import Definitions.hex_64.hex_26.Def_CVQKD_TraceClass_PartialTrace
import Definitions.hex_0c.hex_da.Def_CVQKD_TraceClass_Sandwich

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexOrder ComplexConjugate MatrixOrder Matrix.Norms.L2Operator
namespace CVQKD.TraceClass
open CVQKD.Operator ContinuousLinearMap Matrix
variable {I L F : Type*} [Fintype I] [Fintype L]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The ordinary finite-register tensor product, as actual operator blocks. -/
def tensorTC (Q : Matrix I I ℂ) (zeta : TC F) : TC (Blocks I F) :=
  assemble (fun a b => Q a b • zeta)

@[simp] theorem block_tensorTC (Q : Matrix I I ℂ) (zeta : TC F) (a b : I) :
    block (tensorTC Q zeta) a b = Q a b • zeta := block_assemble _ _ _

theorem marginal_tensorTC (Q : Matrix I I ℂ) (zeta : TC F) :
    marginal (tensorTC Q zeta) = trace zeta • Q := by
  ext a b
  simp [marginal_apply, block_tensorTC, map_smul, mul_comm]

theorem localCross_tensorTC (A B : Matrix L I ℂ) (Q : Matrix I I ℂ) (zeta : TC F) :
    localCross A B (tensorTC Q zeta) = tensorTC (A * Q * Bᴴ) zeta := by
  apply block_ext
  intro l m
  rw [block_localCross, block_tensorTC]
  simp only [block_tensorTC, smul_smul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, Finset.sum_smul, RCLike.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  ring

theorem tensorTC_one_positive [DecidableEq I] (zeta : TC F) (hz : zeta.val.IsPositive) :
    (tensorTC (1 : Matrix I I ℂ) zeta).val.IsPositive := by
  have he : tensorTC (1 : Matrix I I ℂ) zeta =
      ∑ i : I, crossMap (insert (F := F) i) (insert (F := F) i) zeta := by
    simp only [tensorTC, assemble, Matrix.one_apply, ite_smul, one_smul, zero_smul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [if_neg (Ne.symm hba), map_zero]
    · simp
  rw [he]
  simp only [Submodule.coe_sum, crossMap_val]
  exact isPositive_sum (T := fun i : I => insert (F := F) i ∘L zeta.val ∘L (insert (F := F) i).adjoint)
    Finset.univ (fun i _ => hz.conj_adjoint (insert (F := F) i))

theorem tensorTC_positive [DecidableEq I] (Q : Matrix I I ℂ) (hQ : Q.PosSemidef)
    (zeta : TC F) (hz : zeta.val.IsPositive) : (tensorTC Q zeta).val.IsPositive := by
  have hB : CFC.sqrt Q * 1 * (CFC.sqrt Q)ᴴ = Q := by
    rw [mul_one, (CFC.sqrt_nonneg Q).posSemidef.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self Q hQ.nonneg
  rw [← hB, ← localCross_tensorTC]
  exact localCross_positive _ _ (tensorTC_one_positive zeta hz)

@[simp] theorem tensorTC_zero (zeta : TC F) : tensorTC (0 : Matrix I I ℂ) zeta = 0 := by
  simp [tensorTC, assemble]

end CVQKD.TraceClass


