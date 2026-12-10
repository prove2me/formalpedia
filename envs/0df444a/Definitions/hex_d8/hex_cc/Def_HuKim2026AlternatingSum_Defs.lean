-- Prove2me | Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
-- name    : HuKim2026AlternatingSum_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:47:47.436004+00:00
-- url     : https://prove2.me/theorems/d8cc73e2-ed55-51d3-b82c-0daae5cff1ce
-- title:
--   Shift, difference, averaging and its inverse, Lambda, Euler polynomials, alternating sums, Abel sums
-- statement:
--   All polynomials have rational coefficients. shift h = h(x+1); delta h = h(x+1) - h(x); avg h = (h(x) + h(x+1))/2 (the averaging operator A); avgInv f = sum over k from 0 to deg f of (-1/2)^k delta^k f (the finite form of A^{-1} = sum_k (-delta/2)^k), whose value is the companion g of f, the unique polynomial with g(x) + g(x+1) = 2 f(x); Lam f = g(0); euler r = A^{-1}(x^r) is the Euler polynomial E_r; S m f = sum over k < m of (-1)^k f(k); eps a and beta a are the linear functionals sending x^r to E_r(a) and to the Bernoulli polynomial B_r(a) (Mathlib's Polynomial.bernoulli, B_1(x) = x - 1/2); damped h z = sum over k >= 0 of (-1)^k h(k) z^k as a real number, and IsAbelSum h L means the damped series converges for 0 < z < 1 and tends to L as z tends to 1 from below.
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Sections 2, 3 and 6

import Mathlib

/-!
# Definitions for Hu and Kim, "Two endpoints of an alternating sum" (arXiv:2612.13144, 2026)

All polynomials are in `ℚ[X]`.

* `shift h` is `h(x + 1)` (the operator `τ` of Section 6).
* `delta h = h(x + 1) - h(x)` is the forward difference `Δ = τ - I`.
* `avg h = (h(x) + h(x + 1)) / 2` is the averaging operator `A` of Section 2.
* `avgInv f = Σ_{k ≤ deg f} (-1/2)^k Δ^k f` is the inverse `A⁻¹ = Σ_k (-Δ/2)^k` of Section 2
  (a finite sum on each polynomial). Its value is the companion `g` of `f`, the unique polynomial
  with `g(x) + g(x + 1) = 2 f(x)` (statement `existsUnique_companion`).
* `Lam f = g(0) = (A⁻¹ f)(0)` is the functional `Λ`.
* `euler r = A⁻¹ (x^r)` is the Euler polynomial `E_r` (the generating function
  `2 e^{xt} / (1 + e^t)` is the statement `euler_genfun`).
* `S m f = Σ_{k < m} (-1)^k f(k)`.
* `eps a` and `beta a` are the linear functionals with `x^r ↦ E_r(a)` and `x^r ↦ B_r(a)`, where
  `B_r` is Mathlib's Bernoulli polynomial `Polynomial.bernoulli r` (with `B_1(x) = x - 1/2`).
* `damped h z = Σ_k (-1)^k h(k) z^k` (a real series) and `IsAbelSum h L`: the damped series
  converges for `0 < z < 1` and tends to `L` as `z → 1⁻`.
-/

open Polynomial

namespace HuKim2026AlternatingSum

/-- The shift `τ h (x) = h(x + 1)`. -/
noncomputable def shift (h : ℚ[X]) : ℚ[X] := h.comp (X + 1)

/-- The forward difference `Δ h = h(x + 1) - h(x)`. -/
noncomputable def delta (h : ℚ[X]) : ℚ[X] := shift h - h

/-- The averaging operator `(A h)(x) = (h(x) + h(x + 1)) / 2`. -/
noncomputable def avg (h : ℚ[X]) : ℚ[X] := C (1 / 2 : ℚ) * (h + shift h)

/-- `A⁻¹ f = Σ_{k = 0}^{deg f} (-1/2)^k Δ^k f`, the finite form of `Σ_k (-Δ/2)^k`. -/
noncomputable def avgInv (f : ℚ[X]) : ℚ[X] :=
  ∑ k ∈ Finset.range (f.natDegree + 1), C ((-1 / 2 : ℚ) ^ k) * delta^[k] f

/-- `Λ(f) = g(0)`, where `g = A⁻¹ f`. -/
noncomputable def Lam (f : ℚ[X]) : ℚ := (avgInv f).eval 0

/-- The Euler polynomial `E_r = A⁻¹ (x^r)`. -/
noncomputable def euler (r : ℕ) : ℚ[X] := avgInv (X ^ r)

/-- The alternating partial sum `S_m(f) = Σ_{k = 0}^{m - 1} (-1)^k f(k)`. -/
noncomputable def S (m : ℕ) (f : ℚ[X]) : ℚ :=
  ∑ k ∈ Finset.range m, (-1 : ℚ) ^ k * f.eval (k : ℚ)

/-- The linear functional `ε_a` with `ε_a(x^r) = E_r(a)`. -/
noncomputable def eps (a : ℚ) (h : ℚ[X]) : ℚ := h.sum fun r c => c * (euler r).eval a

/-- The linear functional `β_a` with `β_a(x^r) = B_r(a)`. -/
noncomputable def beta (a : ℚ) (h : ℚ[X]) : ℚ :=
  h.sum fun r c => c * (Polynomial.bernoulli r).eval a

/-- The damped series `F_h(z) = Σ_{k ≥ 0} (-1)^k h(k) z^k`, as a real number. -/
noncomputable def damped (h : ℚ[X]) (z : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * ((h.eval (k : ℚ) : ℚ) : ℝ) * z ^ k

/-- `L` is the Abel sum of `Σ_k (-1)^k h(k)`: the damped series converges for `0 < z < 1`
and its sum tends to `L` as `z → 1⁻`. -/
def IsAbelSum (h : ℚ[X]) (L : ℝ) : Prop :=
  (∀ z : ℝ, 0 < z → z < 1 →
      Summable fun k : ℕ => (-1 : ℝ) ^ k * ((h.eval (k : ℚ) : ℚ) : ℝ) * z ^ k) ∧
    Filter.Tendsto (damped h) (nhdsWithin 1 (Set.Ioo 0 1)) (nhds L)

end HuKim2026AlternatingSum


