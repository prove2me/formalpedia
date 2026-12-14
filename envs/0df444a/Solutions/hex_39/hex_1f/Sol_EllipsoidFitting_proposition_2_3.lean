-- Prove2me | solution 1 for EllipsoidFitting.proposition_2_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:53:17.210855+00:00
-- url     : https://prove2.me/submissions/0e178548-9ca0-4934-8a2b-21934ec87f80

import Mathlib
import Definitions.hex_79.hex_75.Def_EllipsoidFitting_primalIter

set_option autoImplicit false

open Matrix

open EllipsoidFitting

namespace P2M_391f7f35

variable {m d : ℕ}

lemma cm_add (v : Fin m → Fin d → ℝ) (A B : Matrix (Fin d) (Fin d) ℝ) :
    constraintMap v (A + B) = constraintMap v A + constraintMap v B := by
  funext t
  simp [constraintMap, Matrix.add_mulVec, dotProduct_add]

lemma cm_smul (v : Fin m → Fin d → ℝ) (a : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    constraintMap v (a • A) = a • constraintMap v A := by
  funext t
  simp [constraintMap, Matrix.smul_mulVec, dotProduct_smul]

noncomputable def Lmap (v : Fin m → Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin m → ℝ) where
  toFun := constraintMap v
  map_add' := cm_add v
  map_smul' := cm_smul v

lemma Lmap_apply (v : Fin m → Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Lmap v A = constraintMap v A := rfl

lemma cm_neg (v : Fin m → Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    constraintMap v (-A) = -constraintMap v A := by
  rw [← Lmap_apply, map_neg, Lmap_apply]

lemma cm_lift (v : Fin m → Fin d → ℝ) (w : Fin m → ℝ) :
    constraintMap v (liftMap v w) = EllipsoidFitting.gram v *ᵥ w := by
  funext t
  simp only [constraintMap, liftMap, EllipsoidFitting.gram]
  rw [Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sum, dotProduct_smul, mulVec]
  conv_rhs => rw [dotProduct]
  apply Finset.sum_congr rfl
  intro x _
  simp only [of_apply, op_smul_eq_mul, smul_eq_mul]
  rw [dotProduct_comm (v x) (v t)]
  ring

lemma cm_projS (v : Fin m → Fin d → ℝ) (hM : IsUnit (EllipsoidFitting.gram v).det)
    (X : Matrix (Fin d) (Fin d) ℝ) :
    constraintMap v (projS v X) = constraintMap v X := by
  rw [projS, cm_lift, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]

lemma cm_correct (v : Fin m → Fin d → ℝ) (hM : IsUnit (EllipsoidFitting.gram v).det)
    (hγ : gammaRatio d m ≠ 1) (X : Matrix (Fin d) (Fin d) ℝ) :
    constraintMap v (correctPrimal v X) = - constraintMap v X := by
  have h1 : (1 - gammaRatio d m) ≠ 0 := sub_ne_zero.mpr (Ne.symm hγ)
  rw [correctPrimal, cm_smul, cm_add, cm_projS v hM, cm_neg, cm_smul]
  funext t
  simp
  field_simp
  ring

lemma primalQ_succ (v : Fin m → Fin d → ℝ) (c : ℝ) (i : ℕ) :
    primalQ v c (i + 1) = primalQ v c i + correctPrimal v (primalH v c i) := rfl

lemma primalH_succ (v : Fin m → Fin d → ℝ) (c : ℝ) (i : ℕ) :
    primalH v c (i + 1) = Ghigh c (primalQ v c (i + 1)) - Ghigh c (primalQ v c i) := rfl

lemma primalQ_zero (v : Fin m → Fin d → ℝ) (c : ℝ) :
    primalQ v c 0 = -(c • perturbR v) := rfl

lemma primalH_zero (v : Fin m → Fin d → ℝ) (c : ℝ) :
    primalH v c 0 = Ghigh c (primalQ v c 0) := rfl

lemma invariant (v : Fin m → Fin d → ℝ) (c : ℝ)
    (hM : IsUnit (EllipsoidFitting.gram v).det) (hγ : gammaRatio d m ≠ 1) (i : ℕ) :
    constraintMap v (Ghigh c (primalQ v c i) - primalH v c i + primalQ v c i) = -(c • eta v) := by
  induction i with
  | zero =>
    rw [primalH_zero, sub_self, zero_add, primalQ_zero, cm_neg, cm_smul,
      perturbR, cm_lift, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM,
      Matrix.one_mulVec]
  | succ i ih =>
    have e : Ghigh c (primalQ v c (i + 1)) - primalH v c (i + 1) + primalQ v c (i + 1) =
        (Ghigh c (primalQ v c i) - primalH v c i + primalQ v c i) +
          (primalH v c i + correctPrimal v (primalH v c i)) := by
      rw [primalH_succ, primalQ_succ]; abel
    rw [e, cm_add, ih, cm_add, cm_correct v hM hγ, add_neg_cancel, add_zero]

end P2M_391f7f35

theorem solution {m d : ℕ} (v : Fin m → Fin d → ℝ) (c : ℝ) (hc : c ≠ 0)
    (hM : IsUnit (gram v).det) (hγ : gammaRatio d m ≠ 1) (i : ℕ) :
    constraintMap v ((1 / c) • cfc Fpos (primalQ v c i)) - (fun _ => (1 : ℝ)) =
      (1 / c) • constraintMap v (primalH v c i) := by
  have hinv := P2M_391f7f35.invariant v c hM hγ i
  have hF : cfc Fpos (primalQ v c i) =
      (Ghigh c (primalQ v c i) - primalH v c i + primalQ v c i) + c • (1 : Matrix (Fin d) (Fin d) ℝ)
        + primalH v c i := by
    rw [Ghigh]; abel
  rw [hF, P2M_391f7f35.cm_smul, P2M_391f7f35.cm_add, P2M_391f7f35.cm_add, hinv,
    P2M_391f7f35.cm_smul]
  funext t
  simp [eta]
  field_simp
  ring
