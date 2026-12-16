-- Prove2me | Definitions.hex_1c.hex_de.Def_Chemotaxis_Wiener_WeightedL1Resolver
-- name    : Chemotaxis_Wiener_WeightedL1Resolver
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:45.682879+00:00
-- url     : https://prove2.me/theorems/1cdeb532-5d64-582c-a68c-6798419b7349
-- title:
--   Periodic Elliptic Resolvent and Its First Derivative
-- statement:
--   For a real parameter $\mu$ and a complex sequence $a$ on $\mathbb Z$, define the resolvent and first-derivative resolvent multipliers by
--   $$
--   (R_\mu a)_n=\frac{a_n}{\mu+(n\pi)^2},\qquad (DR_\mu a)_n=\frac{i n\pi\,a_n}{\mu+(n\pi)^2},\qquad n\in\mathbb Z.
--   $$
--   A reciprocal at a zero denominator is taken to be zero. The bundle also defines the constant $2/\mu+2/\pi^2$. For $\mu>0$, the denominator is positive, the real reciprocal equals its complex modulus and is at most $1/\mu$, and the differentiated symbol has modulus at most $1/(2\sqrt\mu)$. For every $r\in\mathbb N$, $\mu>0$, and $a\in A^r$, both outputs belong to $A^r$ and satisfy $\|R_\mu a\|_{A^r}\le\mu^{-1}\|a\|_{A^r}$ and $\|DR_\mu a\|_{A^r}\le(2\sqrt\mu)^{-1}\|a\|_{A^r}$.
--
--   These bounds control the elliptic resolvent and its spatial derivative on the same weighted coefficient space.
-- source:
--   Chemotaxis/Wiener/WeightedL1Resolver.lean, lines 33-190, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_19.hex_60.Def_Chemotaxis_Wiener_WeightedL1Operators
import Mathlib

set_option maxSynthPendingDepth 3

section
open scoped BigOperators
namespace Chemotaxis.Wiener
/-- The elliptic resolvent multiplier `(R_μ a)_n = a_n / (μ + (nπ)²)`. -/
noncomputable def resolverMul (μ : ℝ) (a : ℤ → ℂ) : ℤ → ℂ :=
  wMul (fun n => ((1 / (μ + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ)) a
/-- The denominator `μ + (nπ)²` is `≥ μ > 0`. -/
 theorem denom_pos {μ : ℝ} (hμ : 0 < μ) (n : ℤ) :
    0 < μ + ((n : ℝ) * Real.pi) ^ 2 := by
  have h : (0 : ℝ) ≤ ((n : ℝ) * Real.pi) ^ 2 := sq_nonneg _
  linarith
/-- The resolver symbol is nonnegative. -/
 theorem symbol_nonneg {μ : ℝ} (hμ : 0 < μ) (n : ℤ) :
    (0 : ℝ) ≤ 1 / (μ + ((n : ℝ) * Real.pi) ^ 2) :=
  le_of_lt (by have := denom_pos hμ n; positivity)
/-- The complex norm of the resolver symbol equals the real symbol. -/
 theorem symbol_norm {μ : ℝ} (hμ : 0 < μ) (n : ℤ) :
    ‖((1 / (μ + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ)‖
      = 1 / (μ + ((n : ℝ) * Real.pi) ^ 2) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (symbol_nonneg hμ n)]
/-- The resolver symbol is bounded by `1/μ` (denominator `≥ μ`). -/
 theorem symbol_le_inv {μ : ℝ} (hμ : 0 < μ) (n : ℤ) :
    ‖((1 / (μ + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ)‖ ≤ 1 / μ := by
  rw [symbol_norm hμ n]
  have hsq : (0 : ℝ) ≤ ((n : ℝ) * Real.pi) ^ 2 := sq_nonneg _
  exact one_div_le_one_div_of_le hμ (by linarith)
/-- **Part A (membership)**: `R_μ` maps `A^r` into `A^r`. -/
theorem memW_resolverMul {r : ℕ} {a : ℤ → ℂ} {μ : ℝ} (hμ : 0 < μ)
    (ha : MemW r a) : MemW r (resolverMul μ a) :=
  memW_wMul (fun n => symbol_le_inv hμ n) ha
/-- **Part A (norm bound)**: `‖R_μ a‖_{A^r} ≤ (1/μ) ‖a‖_{A^r}`. -/
theorem resolverMul_bound {r : ℕ} {a : ℤ → ℂ} {μ : ℝ} (hμ : 0 < μ)
    (ha : MemW r a) : wNorm r (resolverMul μ a) ≤ (1 / μ) * wNorm r a :=
  wNorm_wMul_le (by positivity) (fun n => symbol_le_inv hμ n) ha
/-- The explicit gain constant `C_μ = 2/μ + 2/π²`. -/
noncomputable def resolverGainConst (μ : ℝ) : ℝ := 2 / μ + 2 / Real.pi ^ 2
/-- The first-derivative resolver multiplier `(∂ₓR_μ a)_n = (inπ)/(μ+(nπ)²) · a_n`. -/
noncomputable def derivResolverMul (μ : ℝ) (a : ℤ → ℂ) : ℤ → ℂ :=
  wMul (fun n => (Complex.I * ((n : ℝ) * Real.pi : ℝ))
    * ((1 / (μ + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ)) a
/-- AM-GM: `|nπ|/(μ+(nπ)²) ≤ 1/(2√μ)` from `(|nπ| − √μ)² ≥ 0`. -/
 theorem derivSymbol_le {μ : ℝ} (hμ : 0 < μ) (n : ℤ) :
    ‖(Complex.I * ((n : ℝ) * Real.pi : ℝ))
        * ((1 / (μ + ((n : ℝ) * Real.pi) ^ 2) : ℝ) : ℂ)‖
      ≤ 1 / (2 * Real.sqrt μ) := by
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, symbol_norm hμ n,
    Complex.norm_real]
  have hd : 0 < μ + ((n : ℝ) * Real.pi) ^ 2 := denom_pos hμ n
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  set t : ℝ := (n : ℝ) * Real.pi with ht
  have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ)
  -- ‖t‖ = |t|; goal |t| · (1/(μ+t²)) ≤ 1/(2√μ)
  rw [Real.norm_eq_abs]
  rw [mul_one_div, div_le_div_iff₀ hd (by positivity)]
  -- |t| · (2√μ) ≤ μ + t²
  have hkey : (0 : ℝ) ≤ (|t| - Real.sqrt μ) ^ 2 := sq_nonneg _
  have habst : |t| ^ 2 = t ^ 2 := sq_abs _
  nlinarith [hkey, habst, hsq, hsμ]
/-- **Part C (membership)**: `∂ₓR_μ` maps `A^r` into `A^r`. -/
theorem memW_derivResolverMul {r : ℕ} {a : ℤ → ℂ} {μ : ℝ} (hμ : 0 < μ)
    (ha : MemW r a) : MemW r (derivResolverMul μ a) :=
  memW_wMul (fun n => derivSymbol_le hμ n) ha
/-- **Part C (norm bound)**: `‖∂ₓR_μ a‖_{A^r} ≤ (1/(2√μ)) ‖a‖_{A^r}`. -/
theorem derivResolverMul_bound {r : ℕ} {a : ℤ → ℂ} {μ : ℝ} (hμ : 0 < μ)
    (ha : MemW r a) :
    wNorm r (derivResolverMul μ a) ≤ (1 / (2 * Real.sqrt μ)) * wNorm r a := by
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  exact wNorm_wMul_le (by positivity) (fun n => derivSymbol_le hμ n) ha
end Chemotaxis.Wiener
end


