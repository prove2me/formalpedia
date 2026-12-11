-- Prove2me | Definitions.hex_43.hex_6d.Def_Helfgott_TypeIDefs
-- name    : Helfgott_TypeIDefs
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T02:32:15.703243+00:00
-- url     : https://prove2.me/theorems/436d0f60-f6c3-5799-9475-ed29d7a4e2de
-- title:
--   Type I gap definitions [H, Ch. 4]: Approx2, muSum, Mof, bounds 4.30-4.52
-- statement:
--   Port of the definition layer of [H, Ch. 4] Type I estimates (TernaryGoldbach.MinorArcs.TypeI.lean plus muBound from TypeITotal.lean), under namespace Helfgott: $\log^+$, the Fourier transform $\widehat f(t)=\int e(-xt)f(x)\,dx$, $M=\min(Q/2,D)$ with $Q=x/|\delta q|$, the Diophantine-approximation predicate Approx2, the M\u00f6bius sum $\mu$Sum, $|\eta_2'|_1=8\log 2$, $c_4=1.03884$, muBound, and the book's bounds (4.30)-(4.32), (4.40)-(4.41), (4.50)-(4.52), reusing the platform's $c_0=31.521$, $c_2=6\pi/(5\sqrt{c_0})$, minInv.

import Mathlib
import Definitions.hex_1f.hex_28.Def_TG2_Circle_R
import Definitions.hex_03.hex_c8.Def_TG3_Eta2_R
import Definitions.hex_d7.hex_e3.Def_Helfgott_FirstChoiceParams

/-!
# Type I gap definitions [H, Ch. 4]
Port of `TernaryGoldbach.MinorArcs.TypeI.lean` (defs only) and `TypeITotal.lean:muBound`,
under namespace `Helfgott`, reusing the platform's `c₀ = 31.521`, `c₂`, `minInv`.
-/

namespace Helfgott

open Real Finset
open ArithmeticFunction (vonMangoldt moebius)
open scoped ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

/-- `log⁺ x = max(log x, 0)`. -/
noncomputable def logPlus (x : ℝ) : ℝ := max (Real.log x) 0

/-- The Fourier transform `f̂(t) = ∫ e(-xt) f(x) dx` [H, §2.3]. -/
noncomputable def fourier (f : ℝ → ℝ) (t : ℝ) : ℂ := ∫ x, TernaryGoldbach.e (-(x * t)) * f x

/-- `M = min(Q/2, D)` with `Q = x/|δq|` (`M = D` if `δ = 0`). -/
noncomputable def Mof (x δ : ℝ) (q : ℕ) (D : ℝ) : ℝ :=
  if δ = 0 then D else min (x / (|δ| * q) / 2) D

/-- `2α = a/q + δ/x (mod 1)`, `(a, q) = 1`, `|δ/x| ≤ 1/qQ₀`, `q ≤ Q₀` [H, Lemmas 4.2.2–4.2.4]. -/
def Approx2 (α x δ : ℝ) (a : ℤ) (q : ℕ) (Q₀ : ℝ) : Prop :=
  1 ≤ q ∧ IsCoprime a (q : ℤ) ∧ (∃ k : ℤ, 2 * α = a / q + δ / x + k) ∧
    |δ / x| ≤ 1 / (q * Q₀) ∧ (q : ℝ) ≤ Q₀

open Classical in
/-- `∑_{m ≤ M/q, (m, r) = 1} μ(m)/m · w(m)`. -/
noncomputable def muSum (M : ℝ) (q r : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ m ∈ Icc 1 ⌊M / q⌋₊, if Nat.Coprime m r then (μ m : ℝ) / m * w m else 0

/-- `|η₂'|₁ = 8 log 2` [H, (6.1)]. -/
noncomputable def eta2'L1 : ℝ := 8 * Real.log 2

/-- `c₄ = 1.03884` [H, Lemma 4.2.4]. -/
def c₄ : ℝ := 1.03884

/-- The bound on `|∑_{m ≤ U/q, (m,2q)=1} μ(m)/m|` from (2.20), (2.22). -/
noncomputable def muBound (U : ℝ) (q : ℕ) : ℝ :=
  if 2 * (q : ℝ) ^ 2 < U then
    min 1 (2.8 * (2 * q / Nat.totient (2 * q)) / Real.log (U / (2 * q ^ 2))) else 1

/-- The main term (4.30) of [H, Lemma 4.2.2]. -/
noncomputable def bound_4_30 (x δ : ℝ) (q : ℕ) (D : ℝ) : ℝ :=
  x / (2 * q) * minInv c₀ (π * δ) * |muSum (Mof x δ q D) q (2 * q) fun _ => 1| +
    c₀ * q / x * (1 / 8 - 1 / (2 * π ^ 2)) * (D / q + 1) ^ 2

/-- The error term (4.31) of [H, Lemma 4.2.2], with `c₁ = 1 + |η'₁|/(x/D)`. -/
noncomputable def bound_4_31 (x : ℝ) (q : ℕ) (D : ℝ) : ℝ :=
  let c₁ := 1 + eta2'L1 / (x / D)
  2 * √(c₀ * c₁) / π * D + 3 * c₁ / 2 * (x / q) * logPlus (D / (c₂ * x / q)) +
    √(c₀ * c₁) / π * q * logPlus (D / (q / 2)) +
    2 * eta2'L1 / π * q * max 1 (Real.log (c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * x))) +
    (2 * √(3 * c₀ * c₁) / π + 3 * c₁ / (2 * c₂) + 55 * c₀ * c₂ / (6 * π ^ 2)) * q

/-- The error term (4.32) of [H, Lemma 4.2.2] (case `|δ| ≥ 1/2c₂`). -/
noncomputable def bound_4_32 (x δ : ℝ) (q : ℕ) (D Q₀ ε : ℝ) : ℝ :=
  let c₁ := 1 + eta2'L1 / (x / D)
  let y := x / (|δ| * q)
  2 * √(c₀ * c₁) / π *
      (D + (1 + ε) * min ((⌊y⌋₊ : ℝ) + 1) (2 * D) * (√(3 + 2 * ε) + 1 / 2 * logPlus (2 * D / y))) +
    3 / 2 * c₁ * (2 + (1 + ε) / ε * logPlus (2 * D / y)) * (x / Q₀) +
    35 * c₀ * c₂ / (3 * π ^ 2) * q

/-- The main term (4.40) of [H, Lemma 4.2.3], **corrected** (odd-`n` version). -/
noncomputable def bound_4_40 (x δ : ℝ) (q : ℕ) (D : ℝ) : ℝ :=
  x / (2 * q) * minInv c₀ (π * δ) *
      |muSum (Mof x δ q D) q (2 * q) fun m => Real.log (x / (m * q))| +
    x / (2 * q) * ‖fourier (fun t => Real.log t * TernaryGoldbach.Helfgott.eta2 t) (-(δ / 2))‖ *
      |muSum (Mof x δ q D) q (2 * q) fun _ => 1| +
    c₀ * (1 / 2 - 2 / π ^ 2) * (D ^ 2 / (4 * q * x) * Real.log (rexp (1 / 2) * x / D) + 1 / rexp 1)

/-- The error term (4.41) of [H, Lemma 4.2.3], **slightly weakened** as in the repo. -/
noncomputable def bound_4_41 (x : ℝ) (q : ℕ) (D : ℝ) : ℝ :=
  let c₁ := 1 + eta2'L1 / (x / D)
  2 * √(c₀ * c₁) / π * D * Real.log (rexp 1 * x / D) +
    3 * c₁ / 2 * (x / q) * logPlus (D / (c₂ * x / q)) * Real.log (q / c₂) +
    (2 * eta2'L1 / π * max 1 (Real.log (c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * x))) *
        Real.log x +
      2 * √(c₀ * c₁) / π * (√3 + 1 / 2 * logPlus (D / (q / 2))) * Real.log (q / c₂)) * q +
    3 * c₁ / 2 * √(2 * x / c₂) * Real.log (2 * x / c₂) +
    20 * c₀ * c₂ ^ (3 / 2 : ℝ) / (3 * π ^ 2) * √(2 * x) * Real.log (2 * rexp 1 * x / c₂)

/-- The main term (4.50) of [H, Lemma 4.2.4]. **Corrected** (factor `3/2`). -/
noncomputable def bound_4_50 (x δ : ℝ) (q : ℕ) (U V : ℝ) : ℝ :=
  let D := U * V
  x / (2 * q) * minInv c₀ (π * δ) * Real.log (V * q) +
    (1 / 4 - 1 / π ^ 2) * c₀ *
      (D ^ 2 * Real.log V / (2 * q * x) + 3 * c₄ / 2 * (U * V ^ 2 / x) +
        3 / 2 * ((U + 1) ^ 2 * V / (2 * x) * Real.log q))

/-- The error term (4.51) of [H, Lemma 4.2.4] (case (b)), **as proved** in the repo. -/
noncomputable def bound_4_51 (x : ℝ) (q : ℕ) (U V : ℝ) : ℝ :=
  let D := U * V
  let c₁ := 1 + eta2'L1 / (x / D)
  2 * √(c₀ * c₁) / π *
      (D * Real.log (D / √(rexp 1)) +
        q * (√3 * Real.log (3 * D) + (2 + Real.log D / 2) * logPlus (D / (q / 2)))) +
    3 * c₁ / 2 * (x / q) * Real.log D * logPlus (D / (c₂ * x / q)) +
    2 * eta2'L1 / π * q * max 1 (Real.log (c₀ * rexp 3 * q ^ 2 / (4 * π * eta2'L1 * x))) *
      logPlus (q / 2) +
    3 * c₁ / 2 * √(2 * x / c₂) * (Real.log (3 * √(c₂ * x / 2)) + 1) +
    (2 * √c₀ / π * √(2 * c₂ * x) * (2 + 12 * Real.log (5 * D)) + 5 * c₀ / (6 * π ^ 2))

/-- The error term (4.52) of [H, Lemma 4.2.4] (case (a), `|δ| ≥ 1/2c₂`), **as proved**. -/
noncomputable def bound_4_52 (x δ : ℝ) (q : ℕ) (U V Q₀ ε : ℝ) : ℝ :=
  let D := U * V
  let c₁ := 1 + eta2'L1 / (x / D)
  let y := x / (|δ| * q)
  let Y := min ((⌊y⌋₊ : ℝ) + 1) (2 * D)
  2 * √(c₀ * c₁) / π * (D * Real.log (D / rexp 1) +
      (1 + ε) * Y * (√(3 + 2 * ε) * Real.log (5 * D) + 1 / 2 +
        (2 + Real.log D / 2) * logPlus (2 * D / y))) +
    3 * c₁ / 2 * (2 * Real.log (5 * D) + (1 + ε) / ε * Real.log D * logPlus (2 * D / y)) * (x / Q₀) +
    35 * c₀ * c₂ / (3 * π ^ 2) * q * Real.log D

end Helfgott


