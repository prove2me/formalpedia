-- Prove2me | Definitions.hex_9e.hex_cf.Def_YangMillsTwoState_Defs
-- name    : YangMillsTwoState_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-15T01:55:17.768012+00:00
-- url     : https://prove2.me/theorems/9ecf7e47-1094-5586-8030-3b99e56f307d
-- title:
--   Exact two-state transfer model
-- statement:
--   The explicit two-state matrices and their continuous linear operator realization, including the identity $TQ=\tfrac12Q$ and the resulting discrete transfer datum.
-- source:
--   Original user-supplied auxiliary development for the Yang–Mills research program, final research archive dated 2026-12-15, SHA-256 0e4a839d1cb8c0a526403a4a9f090e1eac368666e4e8673ff288343ddcb65a72; work/LeanYangMills/TwoState.lean, declaration YangMills.twoStateTransfer, lines 39–49. This is a scoped auxiliary result, not a statement from Jaffe–Witten and not a claim of the Clay theorem.

import Definitions.hex_fc.hex_fb.Def_YangMillsTransferCore_Defs

namespace YangMills
open scoped BigOperators

noncomputable def tau : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(3 : ℂ) / 4, (1 : ℂ) / 4; (1 : ℂ) / 4, (3 : ℂ) / 4]

noncomputable def vac : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ) / 2, -(1 : ℂ) / 2; -(1 : ℂ) / 2, (1 : ℂ) / 2]

lemma vac_mul_vac : vac * vac = vac := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [vac, Matrix.mul_apply, Fin.sum_univ_two]

lemma tau_mul_vac : tau * vac = (1 / 2 : ℂ) • vac := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [tau, vac, Matrix.mul_apply, Fin.sum_univ_two]

lemma tau_mul_vac_comm : tau * vac = vac * tau := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [tau, vac, Matrix.mul_apply, Fin.sum_univ_two]

/-- The standard continuous linear operator associated with a `Fin 2` square matrix. -/
noncomputable abbrev op (A : Matrix (Fin 2) (Fin 2) ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toLin (PiLp.basisFun 2 ℂ (Fin 2)) (PiLp.basisFun 2 ℂ (Fin 2)) A)

lemma op_mul_op_apply (A B : Matrix (Fin 2) (Fin 2) ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    op A (op B x) = op (A * B) x := by
  change (Matrix.toLin (PiLp.basisFun 2 ℂ (Fin 2)) (PiLp.basisFun 2 ℂ (Fin 2)) A)
    ((Matrix.toLin (PiLp.basisFun 2 ℂ (Fin 2)) (PiLp.basisFun 2 ℂ (Fin 2)) B) x) =
      (Matrix.toLin (PiLp.basisFun 2 ℂ (Fin 2)) (PiLp.basisFun 2 ℂ (Fin 2)) (A * B)) x
  exact (Matrix.toLin_mul_apply
    (PiLp.basisFun 2 ℂ (Fin 2)) (PiLp.basisFun 2 ℂ (Fin 2))
    (PiLp.basisFun 2 ℂ (Fin 2)) A B x).symm

/-- A two-state, finite-dimensional transfer model with a strict Perron gap. -/
noncomputable def twoStateTransfer : VacuumTransfer (EuclideanSpace ℂ (Fin 2)) where
  T := op tau
  Q := op vac
  Q_idem := by
    ext x
    rw [ContinuousLinearMap.comp_apply, op_mul_op_apply, vac_mul_vac]
  commute := by
    ext x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      op_mul_op_apply, op_mul_op_apply, tau_mul_vac_comm]

lemma twoState_gap_apply (x : EuclideanSpace ℂ (Fin 2)) :
    twoStateTransfer.T (twoStateTransfer.Q x) =
      (1 / 2 : ℂ) • twoStateTransfer.Q x := by
  calc
    op tau (op vac x) = op (tau * vac) x := op_mul_op_apply tau vac x
    _ = op ((1 / 2 : ℂ) • vac) x := by rw [tau_mul_vac]
    _ = (1 / 2 : ℂ) • op vac x := by
      change (Matrix.toLin (PiLp.basisFun 2 ℂ (Fin 2)) (PiLp.basisFun 2 ℂ (Fin 2))
        ((1 / 2 : ℂ) • vac)) x = (1 / 2 : ℂ) •
        (Matrix.toLin (PiLp.basisFun 2 ℂ (Fin 2)) (PiLp.basisFun 2 ℂ (Fin 2)) vac) x
      simp only [map_smul, LinearMap.smul_apply]










end YangMills


