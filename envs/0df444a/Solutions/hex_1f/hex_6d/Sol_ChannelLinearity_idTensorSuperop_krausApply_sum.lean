-- Prove2me | solution 1 for ChannelLinearity.idTensorSuperop_krausApply_sum
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T04:40:11.798149+00:00
-- url     : https://prove2.me/submissions/d82c133e-ee70-46c8-bb23-5b18429c1e8a

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_7e.hex_36.Def_QAlgorithms_Defs_Channel
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_b7.hex_81.Def_QAlgorithms_Papers_Independent_Information100_P34

set_option autoImplicit false

open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P34 (choi)
open scoped Matrix ComplexConjugate Kronecker ComplexOrder MatrixOrder NNReal

noncomputable section

namespace LIB

variable {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]

theorem idTensorSuperop_krausApply_add {m : ℕ} (K : Fin m → Matrix O I ℂ)
    (X Y : Matrix (I × I) (I × I) ℂ) :
    idTensorSuperop (R := I) (krausApply K) (X + Y)
      = idTensorSuperop (R := I) (krausApply K) X
        + idTensorSuperop (R := I) (krausApply K) Y := by
  ext p q
  simp only [idTensorSuperop, Matrix.of_apply, Matrix.add_apply, krausApply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun i' _ => ?_)))
  ring

theorem idTensorSuperop_krausApply_zero {m : ℕ} (K : Fin m → Matrix O I ℂ) :
    idTensorSuperop (R := I) (krausApply K) (0 : Matrix (I × I) (I × I) ℂ) = 0 := by
  ext p q
  simp only [idTensorSuperop, Matrix.of_apply, Matrix.zero_apply]
  rw [show (Matrix.of fun (_ _ : I) => (0:ℂ)) = (0 : Matrix I I ℂ) from rfl]
  simp [krausApply]

/-- A Kraus map extended by a reference is additive over finite sums. -/
theorem idTensorSuperop_krausApply_sum {m : ℕ} {K' : Type*} (K : Fin m → Matrix O I ℂ)
    (s : Finset K') (f : K' → Matrix (I × I) (I × I) ℂ) :
    idTensorSuperop (R := I) (krausApply K) (∑ k ∈ s, f k)
      = ∑ k ∈ s, idTensorSuperop (R := I) (krausApply K) (f k) := by
  classical
  induction s using Finset.induction with
  | empty => simp [idTensorSuperop_krausApply_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, idTensorSuperop_krausApply_add, ih]

end LIB


theorem solution {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] {m : ℕ} {K' : Type*} (K : Fin m → Matrix O I ℂ)
    (s : Finset K') (f : K' → Matrix (I × I) (I × I) ℂ) :
    idTensorSuperop (R := I) (krausApply K) (∑ k ∈ s, f k)
      = ∑ k ∈ s, idTensorSuperop (R := I) (krausApply K) (f k) :=
  LIB.idTensorSuperop_krausApply_sum K s f

end
