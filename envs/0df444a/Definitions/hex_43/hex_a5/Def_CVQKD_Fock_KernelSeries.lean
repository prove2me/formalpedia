-- Prove2me | Definitions.hex_43.hex_a5.Def_CVQKD_Fock_KernelSeries
-- name    : CVQKD_Fock_KernelSeries
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:06.945333+00:00
-- url     : https://prove2.me/theorems/43a50ddd-35a0-574f-ab64-120dd51a5cc4
-- title:
--   CVQKD definitions for Fock / KernelSeries
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Fock.KernelSeries` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Formal power-series coefficients for the finite-sector coherent kernel. These are proved auxiliary algebraic identities. The physical overlap identification and analytic convergence are separate results. Specifically, it provides `coeff_linear_inverse_pow`, `derivative_inverse_pow`, `eq_kernelCoeff_of_recurrence`, `kernelCoeff`, `kernelCoeff_eq_binomial_convolution`, `kernelCoeff_one`, `kernelCoeff_recurrence`, `kernelCoeff_zero`, `kernelSeries`, `kernel_differential`, and 6 further auxiliary declarations (16 declarations in total).
--
--   Mathematically, these definitions belong to the bosonic Fock-space modes, coherent states, and creation/annihilation constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Fock.KernelSeries` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/KernelSeries.lean#L15-L145

import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic

/-!
Formal power-series coefficients for the finite-sector coherent kernel.
These are proved auxiliary algebraic identities. The physical overlap
identification and analytic convergence are separate results.
-/
namespace CVQKD.FockKernelSeries
open PowerSeries

noncomputable def quadratic (T D : ℂ) : PowerSeries ℂ :=
  1 - C T * X + C D * X ^ 2

noncomputable def kernelSeries (n : ℕ) (T D : ℂ) : PowerSeries ℂ :=
  (quadratic T D)⁻¹ ^ n

@[simp] theorem quadratic_constant (T D : ℂ) :
    constantCoeff (quadratic T D) = 1 := by
  simp [quadratic]

theorem derivative_inverse_pow (q : PowerSeries ℂ)
    (hq : constantCoeff q ≠ 0) (n : ℕ) :
    q * derivative ℂ (q⁻¹ ^ n) = -(n : PowerSeries ℂ) * derivative ℂ q * q⁻¹ ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow, derivative_inv']
    simp only [Nat.add_sub_cancel]
    calc
      q * ((↑(n + 1) * q⁻¹ ^ n) * (-q⁻¹ ^ 2 * derivative ℂ q)) =
          -(↑(n + 1) : PowerSeries ℂ) * derivative ℂ q *
            (q * q⁻¹) * (q⁻¹ ^ n * q⁻¹) := by ring
      _ = -(↑(n + 1) : PowerSeries ℂ) * derivative ℂ q * q⁻¹ ^ (n + 1) := by
        rw [PowerSeries.mul_inv_cancel q hq, mul_one, ← pow_succ]

theorem quadratic_derivative (T D : ℂ) :
    derivative ℂ (quadratic T D) = -C T + C (2 * D) * X := by
  simp [quadratic, map_add, map_sub, Derivation.leibniz]
  norm_num [map_ofNat]
  ring

theorem kernel_differential (n : ℕ) (T D : ℂ) :
    quadratic T D * derivative ℂ (kernelSeries n T D) =
      (C ((n : ℂ) * T) - C (2 * n * D) * X) * kernelSeries n T D := by
  rw [kernelSeries, derivative_inverse_pow _ (by simp), quadratic_derivative]
  simp only [map_mul, map_ofNat, map_natCast]
  ring

noncomputable def kernelCoeff (n : ℕ) (T D : ℂ) (k : ℕ) : ℂ :=
  coeff k (kernelSeries n T D)

@[simp] theorem kernelCoeff_zero (n : ℕ) (T D : ℂ) :
    kernelCoeff n T D 0 = 1 := by
  simp [kernelCoeff, kernelSeries]

theorem kernelCoeff_one (n : ℕ) (T D : ℂ) :
    kernelCoeff n T D 1 = n * T := by
  have h := congrArg (coeff 0) (kernel_differential n T D)
  simp only [quadratic, sub_mul, add_mul, one_mul, mul_assoc, map_add,
    map_sub, coeff_C_mul, coeff_zero_X_mul, coeff_derivative] at h
  simp only [show X ^ 2 * derivative ℂ (kernelSeries n T D) =
    X * (X * derivative ℂ (kernelSeries n T D)) by ring,
    coeff_zero_X_mul, mul_zero, sub_zero, add_zero, Nat.cast_zero,
    zero_add, mul_one] at h
  change kernelCoeff n T D 1 = (n : ℂ) * (T * kernelCoeff n T D 0) at h
  simpa using h

 theorem coeff_X_sq_derivative (f : PowerSeries ℂ) (k : ℕ) :
    coeff (k + 1) (X ^ 2 * derivative ℂ f) = k * coeff k f := by
  cases k with
  | zero => simp [pow_two, mul_assoc, coeff_succ_X_mul]
  | succ k =>
    rw [pow_two, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

/-- Exact recurrence for coefficients of `(1 - T X + D X²)⁻ⁿ`.
The `k+2` form avoids truncated natural subtraction at the first two degrees. -/
theorem kernelCoeff_recurrence (n k : ℕ) (T D : ℂ) :
    ((k : ℂ) + 2) * kernelCoeff n T D (k + 2) =
      ((n : ℂ) + k + 1) * T * kernelCoeff n T D (k + 1) -
      (2 * (n : ℂ) + k) * D * kernelCoeff n T D k := by
  have h := congrArg (coeff (k + 1)) (kernel_differential n T D)
  simp only [quadratic, sub_mul, add_mul, one_mul, mul_assoc, map_add,
    map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_sq_derivative,
    coeff_derivative] at h
  simp only [kernelCoeff]
  push_cast at h
  linear_combination h

/-- Any sequence with the exact coherent-kernel recurrence is the coefficient
sequence of the actual inverse-power formal power series. -/
theorem eq_kernelCoeff_of_recurrence (n : ℕ) (T D : ℂ) (F : ℕ → ℂ)
    (h0 : F 0 = 1) (h1 : F 1 = n * T)
    (hrec : ∀ k : ℕ, ((k : ℂ) + 2) * F (k + 2) =
      ((n : ℂ) + k + 1) * T * F (k + 1) - (2 * (n : ℂ) + k) * D * F k) :
    ∀ k : ℕ, F k = kernelCoeff n T D k := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero => simpa using h0
  | one => simpa [kernelCoeff_one] using h1
  | more k ih0 ih1 =>
    have h := hrec k
    rw [ih0, ih1, ← kernelCoeff_recurrence] at h
    exact mul_left_cancel₀ (by exact_mod_cast (show k + 2 ≠ 0 by omega)) h

theorem linear_inverse_eq_rescale (x : ℂ) :
    ((1 : PowerSeries ℂ) - C x * X)⁻¹ = rescale x (mk 1) := by
  apply (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).2
  have h := congrArg (rescale x) (mk_one_mul_one_sub_eq_one ℂ)
  simpa only [map_mul, map_sub, map_one, rescale_X] using h

/-- Imported negative-binomial coefficients transported by the proved
power-series rescaling ring homomorphism. The exponent is positive. -/
theorem coeff_linear_inverse_pow (d k : ℕ) (x : ℂ) :
    coeff k (((1 : PowerSeries ℂ) - C x * X)⁻¹ ^ (d + 1)) =
      ((d + k).choose k : ℂ) * x ^ k := by
  rw [linear_inverse_eq_rescale, ← map_pow, mk_one_pow_eq_mk_choose_add]
  simp only [coeff_rescale, coeff_mk]
  rw [Nat.choose_symm_add]
  ring

theorem quadratic_factor (x y : ℂ) :
    quadratic (x + y) (x * y) =
      ((1 : PowerSeries ℂ) - C x * X) * (1 - C y * X) := by
  simp only [quadratic, map_add, map_mul]
  ring

/-- Closed finite convolution for the kernel coefficients at two roots.
This is the unnormalised degree-probability polynomial from the manuscript. -/
theorem kernelCoeff_eq_binomial_convolution (d k : ℕ) (x y : ℂ) :
    kernelCoeff (d + 1) (x + y) (x * y) k =
      ∑ j ∈ Finset.range (k + 1),
        ((d + j).choose j : ℂ) * ((d + (k - j)).choose (k - j) : ℂ) *
          x ^ j * y ^ (k - j) := by
  rw [kernelCoeff, kernelSeries, quadratic_factor, PowerSeries.mul_inv_rev,
    mul_comm, mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro j hj
  rw [coeff_linear_inverse_pow, coeff_linear_inverse_pow]
  ring

end CVQKD.FockKernelSeries


