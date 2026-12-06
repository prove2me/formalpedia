-- Prove2me | Definitions.hex_9c.hex_99.Def_FiniteFields_LinearAlgebra_TracePower
-- name    : FiniteFields_LinearAlgebra_TracePower
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:30.914495+00:00
-- url     : https://prove2.me/theorems/9c99d8dc-415d-5d78-88db-16746d507278
-- title:
--   Trace powers and the logarithmic derivative of a Fredholm determinant
-- statement:
--   Let $R$ be a commutative ring and $u$ an endomorphism of a free $R$-module $M$ of finite rank. `tracePowerSeries u` is the power series $\sum_{n\ge0}\operatorname{tr}(u^{n+1})X^n\in R[[X]]$.
--
--   Main result: $-\dfrac{d}{dX}\det(1-Xu)\cdot\det(1-Xu)^{-1}=\sum_{n\ge0}\operatorname{tr}(u^{n+1})X^n$ in $R[[X]]$ (`fredholmLogDerivative_eq_tracePowerSeries`), without dividing by integers.
--
--   **Formalization Note.** The proof identifies two inverses of the matrix $1-XA$ over $R[[X]]$ (the adjugate formula and the geometric series $\sum A^nX^n$).
-- source:
--   Standard identity (e.g. Katz, Travaux de Dwork, Sém. Bourbaki 409, §1); formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Definitions.hex_73.hex_c3.Def_FiniteFields_LinearAlgebra_Fredholm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Trace powers and the logarithmic derivative of a Fredholm determinant -/

noncomputable section

open Module Polynomial PowerSeries

namespace FiniteFields.LinearAlgebra

universe u v w

variable {R : Type u} {M : Type v} [CommRing R]
variable [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

def tracePowerSeries (u : Module.End R M) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ LinearMap.trace R M (u ^ (n + 1))

omit [Module.Free R M] [Module.Finite R M] in
@[simp]
theorem coeff_tracePowerSeries (u : Module.End R M) (n : ℕ) :
    PowerSeries.coeff n (tracePowerSeries u) = LinearMap.trace R M (u ^ (n + 1)) := by
  simp [tracePowerSeries]

private def matrixGeometricSeries {ι : Type w} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) :
    Matrix ι ι R⟦X⟧ :=
  fun i j ↦ PowerSeries.mk fun n ↦ (A ^ n) i j

@[simp]
private theorem coeff_matrixGeometricSeries {ι : Type w} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (i j : ι) (n : ℕ) :
    PowerSeries.coeff n (matrixGeometricSeries A i j) = (A ^ n) i j := by
  simp [matrixGeometricSeries]

@[simp]
private theorem constantCoeff_matrixGeometricSeries {ι : Type w} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (i j : ι) :
    PowerSeries.constantCoeff (matrixGeometricSeries A i j) = (A ^ 0) i j := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact coeff_matrixGeometricSeries A i j 0

private theorem one_sub_X_mul_matrixGeometricSeries {ι : Type w} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) :
    (1 - (PowerSeries.X : R⟦X⟧) • A.map PowerSeries.C) * matrixGeometricSeries A = 1 := by
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
      simp [Matrix.mul_apply, Matrix.one_apply]
  | succ n =>
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.map_apply, smul_eq_mul]
      rw [map_sum]
      simp_rw [sub_mul, map_sub]
      simp_rw [mul_assoc]
      simp_rw [PowerSeries.coeff_succ_X_mul]
      simp only [ite_mul, one_mul, zero_mul, apply_ite, map_zero,
        coeff_matrixGeometricSeries, PowerSeries.coeff_C_mul]
      rw [Finset.sum_sub_distrib]
      rw [Fintype.sum_ite_eq]
      rw [← Matrix.mul_apply]
      rw [← pow_succ']
      simp

private theorem coeff_trace_matrixGeometricSeries_mul {ι : Type w} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R) (n : ℕ) :
    PowerSeries.coeff n
        (Matrix.trace (matrixGeometricSeries A * A.map PowerSeries.C)) =
      Matrix.trace (A ^ (n + 1)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum,
    PowerSeries.coeff_mul_C, coeff_matrixGeometricSeries,
    Matrix.map_apply]
  simp_rw [← Matrix.mul_apply]
  rw [← pow_succ]

private theorem map_matrix_C {ι : Type w} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) :
    Polynomial.coeToPowerSeries.ringHom.mapMatrix (A.map Polynomial.C) =
      A.map PowerSeries.C := by
  ext i j n
  simp

private theorem map_one_sub_X_smul {ι : Type w} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) :
    Polynomial.coeToPowerSeries.ringHom.mapMatrix
        (1 - (Polynomial.X : R[X]) • A.map Polynomial.C) =
      1 - (PowerSeries.X : R⟦X⟧) • A.map PowerSeries.C := by
  ext i j n
  simp [Matrix.one_apply]
  rw [mul_comm (A i j)]
  by_cases hij : i = j
  · simpa [hij] using (Polynomial.coeff_one (R := R) (n := n))
  · simp [hij]

private theorem invOfUnit_smul_adjugate_eq_matrixGeometricSeries
    {ι : Type w} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) :
    PowerSeries.invOfUnit
          ((Matrix.det
            (1 - (Polynomial.X : R[X]) • A.map Polynomial.C) : R[X]) : R⟦X⟧) 1 •
        Matrix.adjugate (1 - (PowerSeries.X : R⟦X⟧) • A.map PowerSeries.C) =
      matrixGeometricSeries A := by
  let Bp : Matrix ι ι R[X] :=
    1 - (Polynomial.X : R[X]) • A.map Polynomial.C
  let B : Matrix ι ι R⟦X⟧ :=
    1 - (PowerSeries.X : R⟦X⟧) • A.map PowerSeries.C
  let P : R⟦X⟧ := (Bp.det : R⟦X⟧)
  let Q : R⟦X⟧ := PowerSeries.invOfUnit P 1
  have hmap : Polynomial.coeToPowerSeries.ringHom.mapMatrix Bp = B := by
    exact map_one_sub_X_smul A
  have hdet : B.det = P := by
    calc
      B.det = (Polynomial.coeToPowerSeries.ringHom.mapMatrix Bp).det :=
        congrArg Matrix.det hmap.symm
      _ = Polynomial.coeToPowerSeries.ringHom Bp.det :=
        (RingHom.map_det Polynomial.coeToPowerSeries.ringHom Bp).symm
      _ = P := rfl
  have hconst : PowerSeries.constantCoeff P = 1 := by
    dsimp [P, Bp]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact Matrix.eval_charpolyRev
  have hleft : (Q • B.adjugate) * B = 1 := by
    calc
      (Q • B.adjugate) * B = Q • (B.adjugate * B) := by rw [Matrix.smul_mul]
      _ = Q • (B.det • (1 : Matrix ι ι R⟦X⟧)) := by rw [Matrix.adjugate_mul]
      _ = (Q * B.det) • (1 : Matrix ι ι R⟦X⟧) := by rw [smul_smul]
      _ = 1 := by
        rw [hdet]
        change (PowerSeries.invOfUnit P 1 * P) • (1 : Matrix ι ι R⟦X⟧) = 1
        rw [PowerSeries.invOfUnit_mul P 1 hconst]
        simp
  have hright : B * matrixGeometricSeries A = 1 := by
    exact one_sub_X_mul_matrixGeometricSeries A
  change Q • B.adjugate = matrixGeometricSeries A
  calc
    Q • B.adjugate = (Q • B.adjugate) * 1 := by rw [Matrix.mul_one]
    _ = (Q • B.adjugate) * (B * matrixGeometricSeries A) := by rw [hright]
    _ = ((Q • B.adjugate) * B) * matrixGeometricSeries A := by rw [Matrix.mul_assoc]
    _ = matrixGeometricSeries A := by rw [hleft, Matrix.one_mul]

theorem coeff_fredholmLogDerivative (u : Module.End R M) (n : ℕ) :
    PowerSeries.coeff n (fredholmLogDerivative u) = LinearMap.trace R M (u ^ (n + 1)) := by
  let b := Module.Free.chooseBasis R M
  let A := LinearMap.toMatrix b b u
  have hlog :
      fredholmLogDerivative u =
        Matrix.trace (matrixGeometricSeries A * A.map PowerSeries.C) := by
    rw [logDerivative_fredholmDeterminant u b]
    rw [fredholmDeterminant_eq_det u b]
    let Bp : Matrix _ _ R[X] :=
      1 - (Polynomial.X : R[X]) • A.map Polynomial.C
    let B : Matrix _ _ R⟦X⟧ :=
      1 - (PowerSeries.X : R⟦X⟧) • A.map PowerSeries.C
    let Q : R⟦X⟧ := PowerSeries.invOfUnit (Bp.det : R⟦X⟧) 1
    have hnum :
        ((Matrix.trace (Bp.adjugate * A.map Polynomial.C) : R[X]) : R⟦X⟧) =
          Matrix.trace (B.adjugate * A.map PowerSeries.C) := by
      calc
        ((Matrix.trace (Bp.adjugate * A.map Polynomial.C) : R[X]) : R⟦X⟧) =
            Polynomial.coeToPowerSeries.ringHom
              (Matrix.trace (Bp.adjugate * A.map Polynomial.C)) := rfl
        _ = Matrix.trace
              (Polynomial.coeToPowerSeries.ringHom.mapMatrix
                (Bp.adjugate * A.map Polynomial.C)) :=
              AddMonoidHom.map_trace Polynomial.coeToPowerSeries.ringHom _
        _ = Matrix.trace (B.adjugate * A.map PowerSeries.C) := by
              rw [map_mul, RingHom.map_adjugate, map_matrix_C]
              change Matrix.trace
                ((Polynomial.coeToPowerSeries.ringHom.mapMatrix Bp).adjugate *
                  A.map PowerSeries.C) = _
              rw [show Polynomial.coeToPowerSeries.ringHom.mapMatrix Bp = B by
                exact map_one_sub_X_smul A]
    have hres : Q • B.adjugate = matrixGeometricSeries A := by
      exact invOfUnit_smul_adjugate_eq_matrixGeometricSeries A
    change ((Matrix.trace (Bp.adjugate * A.map Polynomial.C) : R[X]) : R⟦X⟧) * Q = _
    rw [hnum]
    calc
      Matrix.trace (B.adjugate * A.map PowerSeries.C) * Q =
          Q * Matrix.trace (B.adjugate * A.map PowerSeries.C) := by rw [mul_comm]
      _ = Matrix.trace (Q • (B.adjugate * A.map PowerSeries.C)) := by
        rw [Matrix.trace_smul]
        rfl
      _ = Matrix.trace ((Q • B.adjugate) * A.map PowerSeries.C) := by
        rw [Matrix.smul_mul]
      _ = Matrix.trace (matrixGeometricSeries A * A.map PowerSeries.C) := by rw [hres]
  rw [hlog, coeff_trace_matrixGeometricSeries_mul]
  rw [LinearMap.trace_eq_matrix_trace R b, LinearMap.toMatrix_pow]

theorem fredholmLogDerivative_eq_tracePowerSeries (u : Module.End R M) :
    fredholmLogDerivative u = tracePowerSeries u := by
  ext n
  rw [coeff_fredholmLogDerivative, coeff_tracePowerSeries]

end FiniteFields.LinearAlgebra


