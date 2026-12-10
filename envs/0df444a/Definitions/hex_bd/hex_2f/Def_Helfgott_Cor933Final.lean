-- Prove2me | Definitions.hex_bd.hex_2f.Def_Helfgott_Cor933Final
-- name    : Helfgott_Cor933Final
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-10T07:56:30.387271+00:00
-- url     : https://prove2.me/theorems/bd2fa372-9e1c-5a12-b002-65f7ff3d2615
-- title:
--   [H, Cor 9.3.3] assembled
-- statement:
--   [H, Cor 9.3.3] 的完整装配：$\eta_*=\eta_2*_M\eta$，$x\ge4$，$\chi$ 模 $q$ 原特征，GRH 到高度 $T_0\ge\max(10\pi|\delta|,50)$，则 $\sum\Lambda(n)\chi(n)e(\delta n/x)\eta_*(n/x)=[q=1]\hat\eta_*(-\delta)x+O^*(\mathrm{err933N}\,x)$。

import Mathlib
import Definitions.hex_27.hex_41.Def_Helfgott_Prop932C

open Real MeasureTheory FourierTransform Filter Complex
open scoped BigOperators

namespace TernaryGoldbach.MajorArcs

noncomputable def expδ (T0 δ : ℝ) : ℝ :=
  if δ = 0 then 0 else Real.exp (-0.1065 * T0 ^ 2 / (π * δ) ^ 2)

/-- The error term (9.57) of [H, Prop 9.3.2]. -/
noncomputable def err932 (q : ℕ) (T0 δ x : ℝ) : ℝ :=
  T0 * Real.log (q * T0 / (2 * π)) * (6.11 * Real.exp (-0.1598 * T0) + 1.578 * expδ T0 δ) +
    (1.22 * √T0 * Real.log (q * T0) + 5.056 * √T0 + 1.423 * Real.log q + 37.19) / √x +
    (3 + 11 * |δ|) / x + (Real.log q + 6) * (1 + 6 * |δ|) / (x * √x)

end TernaryGoldbach.MajorArcs


/-!
# Helfgott's objects

Definitions of the smoothing functions, exponential sums and major arcs used in the final
chapter of H. A. Helfgott, *The ternary Goldbach problem*, arXiv:1501.05438v2 [H].

[H, Ch. 14] works with

* `η₊(t) = h₂₀₀(t) · t · e^{-t²/2}` [H, (7.4)] where `h_H(t) = ∫₀^∞ h(t/y) F_H(y) dy/y` [H, (7.6)],
  `h(t) = t²(2 - t)³ e^{t - 1/2}` on `[0, 2]` (zero elsewhere) [H, (7.5)],
  `F_H(y) = sin(H log y)/(π log y)`;
* `η_*(t) = (η₂ *_M φ)(κt)` with `κ = 49`, `φ(t) = t² e^{-t²/2}`, and
  `η₂(t) = 4 max(log 2 - |log 2t|, 0) = (η₁ *_M η₁)(t)`, `η₁ = 2 · 1_{[1/2, 1]}` [H, (11.10)]
  (the opening of [H, Ch. 14] misprints `η₁` as `2 · 1_{[-1/2, 1/2]}`);
* `S_η(α, x) = ∑ₙ ArithmeticFunction.vonMangoldt(n) e(αn) η(n/x)` [H, (10.1)];
* the major arcs `𝔐_{δ₀,r}` of [H, (10.5)] with `δ₀ = 8`, `r = 150000`;
* `x = N / (2 + 9/(196 √(2π)))` [H, (14.15)].
-/

open Complex MeasureTheory ArithmeticFunction

namespace TernaryGoldbach.Helfgott

/-- Mellin convolution `(f *_M g)(t) = ∫₀^∞ f(r) g(t/r) dr/r`. -/
noncomputable def mellinConv (f g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0:ℝ), f r * g (t / r) / r

/-- `h(t) = t²(2 - t)³ e^{t - 1/2}` on `[0, 2]`, zero elsewhere [H, (7.5)]. -/
noncomputable def hBase (t : ℝ) : ℝ :=
  if t ∈ Set.Icc (0:ℝ) 2 then t ^ 2 * (2 - t) ^ 3 * Real.exp (t - 1 / 2) else 0

/-- `F_H(y) = sin(H log y) / (π log y)` [H, (7.6)]. -/
noncomputable def F (H y : ℝ) : ℝ := Real.sin (H * Real.log y) / (Real.pi * Real.log y)

/-- `h_H(t) = ∫₀^∞ h(t/y) F_H(y) dy/y` [H, (7.6)]. -/
noncomputable def hH (H t : ℝ) : ℝ :=
  ∫ y in Set.Ioi (0:ℝ), hBase (t / y) * F H y / y

/-- `η₊(t) = h₂₀₀(t) · t · e^{-t²/2}` [H, (7.4)]. -/
noncomputable def etaPlus (t : ℝ) : ℝ := hH 200 t * t * Real.exp (-t ^ 2 / 2)

/-- `η₂(t) = 4 max(log 2 - |log 2t|, 0)` for `t > 0` (and `0` for `t ≤ 0`) [H, (11.10)]. -/
noncomputable def eta2 (t : ℝ) : ℝ :=
  if 0 < t then 4 * max (Real.log 2 - |Real.log (2 * t)|) 0 else 0

/-- `κ = 49`. -/
def κ : ℝ := 49

/-- `η_*(t) = (η₂ *_M φ)(κt)`. -/
noncomputable def etaStar (t : ℝ) : ℝ := mellinConv eta2 phi (κ * t)

/-- The smoothed exponential sum `S_η(α, x) = ∑ₙ ArithmeticFunction.vonMangoldt(n) η(n/x) e(nα)` [H, (10.1)]. -/
noncomputable def S (η : ℝ → ℝ) (x α : ℝ) : ℂ :=
  ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n * η (n / x) : ℝ) : ℂ) * e (n * α)

/-- The major arcs `𝔐_{δ₀,r}` [H, (10.5)], lifted from `ℝ/ℤ` to `ℝ`: intervals of radius
`δ₀r/(2qx)` around `a/q` for odd `q ≤ r`, and of radius `δ₀r/(qx)` for even `q ≤ 2r`,
where `gcd(a, q) = 1`. -/
noncomputable def majorArcs (δ₀ r x : ℝ) : Set ℝ :=
  (⋃ (q : ℕ) (_ : 1 ≤ q ∧ (q : ℝ) ≤ r ∧ Odd q) (a : ℤ) (_ : IsCoprime a (q : ℤ)),
      Set.Ioo (a / q - δ₀ * r / (2 * q * x)) (a / q + δ₀ * r / (2 * q * x))) ∪
  (⋃ (q : ℕ) (_ : 1 ≤ q ∧ (q : ℝ) ≤ 2 * r ∧ Even q) (a : ℤ) (_ : IsCoprime a (q : ℤ)),
      Set.Ioo (a / q - δ₀ * r / (q * x)) (a / q + δ₀ * r / (q * x)))

theorem measurableSet_majorArcs (δ₀ r x : ℝ) : MeasurableSet (majorArcs δ₀ r x) := by
  unfold majorArcs
  refine MeasurableSet.union ?_ ?_ <;>
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioo

/-- Helfgott's parameter `r₀ = 150000`. -/
def r₀ : ℝ := 150000

/-- `x = N / (2 + 9/(196 √(2π)))` [H, (14.15)]. -/
noncomputable def xOf (N : ℕ) : ℝ := N / (2 + 9 / (196 * √(2 * Real.pi)))

/-- The circle method integrand `S_{η₊}(α, x)² S_{η_*}(α, x) e(-Nα)` of [H, (14.50)]. -/
noncomputable def integrand (N : ℕ) (α : ℝ) : ℂ :=
  S etaPlus (xOf N) α ^ 2 * S etaStar (xOf N) α * e (-(N * α))

open Classical in
/-- The weighted count of representations `N = n₁ + n₂ + n₃` with every `nᵢ` satisfying `P`:
`∑ ArithmeticFunction.vonMangoldt(n₁)ArithmeticFunction.vonMangoldt(n₂)ArithmeticFunction.vonMangoldt(n₃) η₊(n₁/x) η₊(n₂/x) η_*(n₃/x)` (the left side of [H, (14.50)]). -/
noncomputable def repSum (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ n₁ ∈ Finset.range (N + 1), ∑ n₂ ∈ Finset.range (N + 1), ∑ n₃ ∈ Finset.range (N + 1),
    if n₁ + n₂ + n₃ = N ∧ P n₁ ∧ P n₂ ∧ P n₃ then
      ArithmeticFunction.vonMangoldt n₁ * ArithmeticFunction.vonMangoldt n₂ * ArithmeticFunction.vonMangoldt n₃ * etaPlus (n₁ / xOf N) * etaPlus (n₂ / xOf N) *
        etaStar (n₃ / xOf N)
    else 0

end TernaryGoldbach.Helfgott


/-!
# Decay of Helfgott's smoothing functions

We prove Gaussian decay bounds

* `|η₊(t)| ≤ (2000/π) t e^{-t²/2}` (via `|h_H(t)| ≤ 10 H / π`), and
* `|η_*(t)| ≤ 144 κ² t² e^{-κ²t²/2}`,

for `t ≥ 0`.  From these, `∑ₙ ArithmeticFunction.vonMangoldt(n) |η(n/x)|` converges for `x > 0`, so `S_η(α, x)` is an
absolutely (and uniformly) convergent series.  The constants are crude; we only need
summability.

Proved, with no `sorry`.
-/

open MeasureTheory
open ArithmeticFunction (vonMangoldt_nonneg vonMangoldt_le_log)
open scoped ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.Helfgott

/-! ## Summability from Gaussian decay -/

/-- `e^{-ct²} ≤ e^{1/(4c)} e^{-t}`. -/
theorem exp_neg_sq_le (c t : ℝ) (hc : 0 < c) :
    Real.exp (-c * t ^ 2) ≤ Real.exp (1 / (4 * c)) * Real.exp (-t) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have : 0 ≤ c * (t - 1 / (2 * c)) ^ 2 := by positivity
  have e : c * (t - 1 / (2 * c)) ^ 2 = c * t ^ 2 - t + 1 / (4 * c) := by
    field_simp; ring
  linarith

/-- If `|η(t)| ≤ C tᵏ e^{-ct²}` for `t ≥ 0`, then `∑ₙ ArithmeticFunction.vonMangoldt(n) |η(n/x)|` converges for `x > 0`. -/
theorem summable_vonMangoldt_mul {η : ℝ → ℝ} {x C c : ℝ} {k : ℕ} (hx : 0 < x) (hc : 0 < c)
    (hη : ∀ t, 0 ≤ t → |η t| ≤ C * t ^ k * Real.exp (-c * t ^ 2)) :
    Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n * η (n / x) : ℝ) : ℂ)‖ := by
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul (k + 1) (inv_pos.2 hx)).mul_left
    (|C| * (x⁻¹) ^ k * Real.exp (1 / (4 * c)))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg vonMangoldt_nonneg]
  have ht : (0:ℝ) ≤ n / x := by positivity
  have hArithmeticFunction.vonMangoldt : ArithmeticFunction.vonMangoldt n ≤ n := vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg n))
  calc ArithmeticFunction.vonMangoldt n * |η (n / x)| ≤ n * (|C| * (n / x) ^ k * (Real.exp (1 / (4 * c)) * Real.exp (-(n / x)))) := by
        refine mul_le_mul hArithmeticFunction.vonMangoldt ((hη _ ht).trans ?_) (abs_nonneg _) (Nat.cast_nonneg n)
        refine mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          (exp_neg_sq_le c _ hc) (Real.exp_pos _).le (by positivity)
    _ = _ := by
        rw [div_eq_mul_inv, mul_pow, neg_mul, mul_comm (x⁻¹) (n : ℝ)]
        ring

/-! ## `η_*` -/

theorem eta2_nonneg (r : ℝ) : 0 ≤ eta2 r := by
  unfold eta2; split_ifs <;> positivity

theorem eta2_le (r : ℝ) : eta2 r ≤ 3 := by
  unfold eta2
  have := Real.log_two_lt_d9
  split_ifs
  · have : max (Real.log 2 - |Real.log (2 * r)|) 0 ≤ Real.log 2 :=
      max_le (by linarith [abs_nonneg (Real.log (2 * r))]) (Real.log_nonneg (by norm_num))
    linarith
  · norm_num

theorem eta2_eq_zero {r : ℝ} (h : r ∉ Set.Ioo (1/4 : ℝ) 1) : eta2 r = 0 := by
  unfold eta2
  split_ifs with hr
  · simp only [Set.mem_Ioo, not_and_or, not_lt] at h
    rw [max_eq_right, mul_zero]
    rw [sub_nonpos]
    rcases h with h | h
    · rw [abs_of_nonpos (Real.log_nonpos (by positivity) (by linarith))]
      have : Real.log (2 * r) ≤ Real.log (1/2) := Real.log_le_log (by positivity) (by linarith)
      rw [one_div, Real.log_inv] at this
      linarith
    · rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
      exact Real.log_le_log (by norm_num) (by linarith)
  · rfl

theorem phi_le {u s : ℝ} (hu : 0 ≤ u) (h1 : u ≤ s) (h2 : s ≤ 4 * u) :
    phi s ≤ 16 * u ^ 2 * Real.exp (-u ^ 2 / 2) := by
  unfold phi
  have hs : 0 ≤ s := hu.trans h1
  apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
  · nlinarith
  · rw [Real.exp_le_exp]
    have : u ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hu h1 2
    linarith

theorem abs_mellinConv_eta2_phi_le {u : ℝ} (hu : 0 ≤ u) :
    |mellinConv eta2 phi u| ≤ 144 * u ^ 2 * Real.exp (-u ^ 2 / 2) := by
  set K := 3 * (16 * u ^ 2 * Real.exp (-u ^ 2 / 2)) * 4
  have hK : 0 ≤ K := by positivity
  set g := (Set.Ioo (1/4 : ℝ) 1).indicator fun _ => K
  have hgint : Integrable g := by
    refine (integrable_indicator_iff measurableSet_Ioo).2 ?_
    exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hbound : ∀ r, ‖eta2 r * phi (u / r) / r‖ ≤ g r := by
    intro r
    by_cases hr : r ∈ Set.Ioo (1/4 : ℝ) 1
    · simp only [g, Set.indicator_of_mem hr]
      obtain ⟨h1, h2⟩ := hr
      have hr0 : 0 < r := by linarith
      have hphi0 : 0 ≤ phi (u / r) := by unfold phi; positivity
      have hphi := phi_le (s := u / r) hu ((le_div_iff₀ hr0).2 (by nlinarith))
        ((div_le_iff₀ hr0).2 (by nlinarith))
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (eta2_nonneg r),
        abs_of_nonneg hphi0, abs_of_pos hr0, div_le_iff₀ hr0]
      calc eta2 r * phi (u / r) ≤ 3 * (16 * u ^ 2 * Real.exp (-u ^ 2 / 2)) :=
            mul_le_mul (eta2_le r) hphi hphi0 (by norm_num)
        _ ≤ K * r := by
            simp only [K]; nlinarith [show (0:ℝ) ≤ 16 * u ^ 2 * Real.exp (-u ^ 2 / 2) by positivity]
    · rw [eta2_eq_zero hr, zero_mul, zero_div, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hK) r
  have := norm_integral_le_of_norm_le (μ := volume.restrict (Set.Ioi 0)) hgint.integrableOn
    (Filter.Eventually.of_forall hbound)
  rw [Real.norm_eq_abs] at this
  refine (this.trans (setIntegral_le_integral hgint
    (Filter.Eventually.of_forall fun r => Set.indicator_nonneg (fun _ _ => hK) r))).trans ?_
  rw [integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le (by norm_num), smul_eq_mul]
  simp only [K]
  nlinarith [show (0:ℝ) ≤ u ^ 2 * Real.exp (-u ^ 2 / 2) by positivity]

theorem abs_etaStar_le {t : ℝ} (ht : 0 ≤ t) :
    |etaStar t| ≤ 144 * κ ^ 2 * t ^ 2 * Real.exp (-(κ ^ 2 / 2) * t ^ 2) := by
  have := abs_mellinConv_eta2_phi_le (u := κ * t) (by rw [κ]; positivity)
  unfold etaStar
  have e1 : 144 * κ ^ 2 * t ^ 2 * Real.exp (-(κ ^ 2 / 2) * t ^ 2) =
      144 * (κ * t) ^ 2 * Real.exp (-(κ * t) ^ 2 / 2) := by ring_nf
  rw [e1]; exact this

/-! ## `η₊` -/

theorem hBase_eq_zero {u : ℝ} (hu : 2 ≤ u) : hBase u = 0 := by
  unfold hBase
  split_ifs with h
  · have : u = 2 := le_antisymm h.2 hu
    subst this; norm_num
  · rfl

/-- `e^{-1/2} ≤ 1/1.625`. -/
theorem exp_neg_half_le : Real.exp (-(1 / 2)) ≤ 1 / 1.625 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 1 / 2) (by norm_num)
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem abs_hBase_le (u : ℝ) : |hBase u| ≤ 5 * u ^ 2 := by
  unfold hBase
  split_ifs with h
  · obtain ⟨h0, h2⟩ := h
    -- `(2 - u)³ = 8 (1 - u/2)³ ≤ 8 e^{-3u/2}`, so `(2 - u)³ e^{u - 1/2} ≤ 8 e^{-1/2} ≤ 5`.
    have h1 : 1 - u / 2 ≤ Real.exp (-(u / 2)) := by linarith [Real.add_one_le_exp (-(u / 2))]
    have h3 : (1 - u / 2) ^ 3 ≤ Real.exp (-(u / 2)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) h1 3
    have key : (2 - u) ^ 3 * Real.exp (u - 1 / 2) ≤ 5 := by
      have e1 : (2 - u) ^ 3 = 8 * (1 - u / 2) ^ 3 := by ring
      have e2 : Real.exp (-(u / 2)) ^ 3 * Real.exp (u - 1 / 2) = Real.exp (-(u / 2) - 1 / 2) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
      have e3 : Real.exp (-(u / 2) - 1 / 2) ≤ Real.exp (-(1 / 2)) :=
        Real.exp_le_exp.2 (by linarith)
      have := exp_neg_half_le
      rw [e1]
      calc 8 * (1 - u / 2) ^ 3 * Real.exp (u - 1 / 2)
          ≤ 8 * Real.exp (-(u / 2)) ^ 3 * Real.exp (u - 1 / 2) := by gcongr
        _ = 8 * Real.exp (-(u / 2) - 1 / 2) := by rw [mul_assoc, e2]
        _ ≤ 5 := by linarith
    have h3' : 0 ≤ (2 - u) ^ 3 := pow_nonneg (by linarith) 3
    rw [abs_of_nonneg (by positivity)]
    calc u ^ 2 * (2 - u) ^ 3 * Real.exp (u - 1 / 2)
        = u ^ 2 * ((2 - u) ^ 3 * Real.exp (u - 1 / 2)) := by ring
      _ ≤ u ^ 2 * 5 := by gcongr
      _ = 5 * u ^ 2 := by ring
  · simp; positivity

theorem abs_F_le {H : ℝ} (hH : 0 ≤ H) (y : ℝ) : |F H y| ≤ H / Real.pi := by
  unfold F
  rcases eq_or_ne (Real.log y) 0 with h | h
  · simp [h]; positivity
  · rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, div_le_div_iff₀ (by positivity) Real.pi_pos]
    have := Real.abs_sin_le_abs (x := H * Real.log y)
    rw [abs_mul, abs_of_nonneg hH] at this
    nlinarith [Real.pi_pos]

theorem abs_hH_le {H : ℝ} (hH0 : 0 ≤ H) {t : ℝ} (ht : 0 ≤ t) :
    |hH H t| ≤ 10 * H / Real.pi := by
  rcases ht.eq_or_lt with h0 | ht
  · subst h0
    have : hH H 0 = 0 := by
      unfold hH; simp [hBase]
    rw [this, abs_zero]; positivity
  set K := 5 * (H / Real.pi) * t ^ 2
  have hK : 0 ≤ K := by positivity
  have ht2 : 0 < t / 2 := by positivity
  set g := (Set.Ioi (t / 2)).indicator fun y : ℝ => K * y ^ (-3 : ℝ)
  have hgint : Integrable g := by
    refine (integrable_indicator_iff measurableSet_Ioi).2 ?_
    exact (integrableOn_Ioi_rpow_of_lt (by norm_num) ht2).const_mul K
  have hg0 : ∀ y, 0 ≤ g y := fun y => Set.indicator_nonneg
    (fun y hy => mul_nonneg hK (Real.rpow_nonneg (ht2.le.trans (le_of_lt hy)) _)) y
  have hbound : ∀ᵐ y ∂(volume.restrict (Set.Ioi (0:ℝ))),
      ‖hBase (t / y) * F H y / y‖ ≤ g y := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun y hy => ?_)
    have hy : (0:ℝ) < y := hy
    by_cases hyt : y ∈ Set.Ioi (t / 2)
    · simp only [g, Set.indicator_of_mem hyt]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hy, div_le_iff₀ hy]
      have hrp : y ^ (-3 : ℝ) * y = (y ^ 2)⁻¹ := by
        rw [Real.rpow_neg hy.le, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
        field_simp
      calc |hBase (t / y)| * |F H y| ≤ 5 * (t / y) ^ 2 * (H / Real.pi) :=
            mul_le_mul (abs_hBase_le _) (abs_F_le hH0 y) (abs_nonneg _) (by positivity)
        _ = K * y ^ (-3 : ℝ) * y := by
            rw [mul_assoc K, hrp]; simp only [K]; field_simp
    · have : 2 ≤ t / y := by
        simp only [Set.mem_Ioi, not_lt] at hyt
        rw [le_div_iff₀ hy]; linarith
      rw [hBase_eq_zero this, zero_mul, zero_div, norm_zero]
      exact hg0 y
  have := norm_integral_le_of_norm_le hgint.integrableOn hbound
  rw [Real.norm_eq_abs] at this
  refine (this.trans (setIntegral_le_integral hgint (Filter.Eventually.of_forall hg0))).trans ?_
  rw [integral_indicator measurableSet_Ioi, MeasureTheory.integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) ht2]
  have : (t / 2) ^ ((-3 : ℝ) + 1) = 4 / t ^ 2 := by
    rw [show (-3 : ℝ) + 1 = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg ht2.le, Real.rpow_natCast]
    field_simp; ring
  rw [this]
  simp only [K]
  apply le_of_eq
  field_simp
  ring

theorem abs_etaPlus_le {t : ℝ} (ht : 0 ≤ t) :
    |etaPlus t| ≤ 10 * 200 / Real.pi * t ^ 1 * Real.exp (-(1 / 2) * t ^ 2) := by
  unfold etaPlus
  rw [abs_mul, abs_mul, abs_of_nonneg ht, abs_of_pos (Real.exp_pos _), pow_one]
  have : -(1 / 2) * t ^ 2 = -t ^ 2 / 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (abs_hH_le (by norm_num) ht) ht)
    (Real.exp_pos _).le

/-! ## Summability of the coefficients of `S_{η₊}` and `S_{η_*}` -/

theorem summable_etaPlus {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n * etaPlus (n / x) : ℝ) : ℂ)‖ :=
  summable_vonMangoldt_mul hx (by norm_num) fun _ ht => abs_etaPlus_le ht

theorem summable_etaStar {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n * etaStar (n / x) : ℝ) : ℂ)‖ :=
  summable_vonMangoldt_mul hx (by rw [κ]; norm_num) fun _ ht => abs_etaStar_le ht

end TernaryGoldbach.Helfgott


/-!
# Explicit formulas for `η₂`

`η₂(t) = 4 log(4t)` on `[1/4, 1/2]`, `η₂(t) = -4 log t` on `[1/2, 1]`, and `|η₂|₁ = 1`
[H, (6.1)].  `η₂` is continuous and compactly supported, and its total variation is
`|η₂'|₁ = 8 log 2` (`eVariationOn_eta2`).

Proved, with no `sorry`.
-/

open Real MeasureTheory

namespace TernaryGoldbach.Helfgott

theorem eta2_eq_left {t : ℝ} (h1 : 1 / 4 ≤ t) (h2 : t ≤ 1 / 2) : eta2 t = 4 * Real.log (4 * t) := by
  have ht : 0 < t := by linarith
  have hl : Real.log (2 * t) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have h4 : Real.log (4 * t) = Real.log 2 + Real.log (2 * t) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]; ring_nf
  have h40 : 0 ≤ Real.log (4 * t) := Real.log_nonneg (by linarith)
  unfold eta2
  rw [if_pos ht, abs_of_nonpos hl, max_eq_left (by linarith)]
  rw [h4]; ring

theorem eta2_eq_right {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 1) : eta2 t = -4 * Real.log t := by
  have ht : 0 < t := by linarith
  have hl : 0 ≤ Real.log (2 * t) := Real.log_nonneg (by linarith)
  have h2t : Real.log (2 * t) = Real.log 2 + Real.log t := Real.log_mul (by norm_num) (by linarith)
  have hlt : Real.log t ≤ 0 := Real.log_nonpos ht.le h2
  unfold eta2
  rw [if_pos ht, abs_of_nonneg hl, max_eq_left (by linarith)]
  rw [h2t]; ring

theorem continuousOn_eta2 : ContinuousOn eta2 (Set.Icc (1 / 4) 1) := by
  have hc : ContinuousOn (fun t : ℝ => 4 * max (Real.log 2 - |Real.log (2 * t)|) 0)
      (Set.Icc (1 / 4) 1) := by
    refine ContinuousOn.mul continuousOn_const (ContinuousOn.sup ?_ continuousOn_const)
    refine continuousOn_const.sub (ContinuousOn.abs ?_)
    exact (continuousOn_const.mul continuousOn_id).log fun t ht => by
      change (2 : ℝ) * t ≠ 0
      exact (mul_pos two_pos (lt_of_lt_of_le (by norm_num) ht.1)).ne'
  refine hc.congr fun t ht => ?_
  simp only [Set.mem_Icc] at ht
  simp only [eta2, if_pos (show (0:ℝ) < t by linarith)]

/-- `|η₂|₁ = 1`. -/
theorem integral_abs_eta2 : ∫ t, |eta2 t| = 1 := by
  have habs : (fun t => |eta2 t|) = (Set.Icc (1 / 4 : ℝ) 1).indicator eta2 := by
    funext t
    by_cases ht : t ∈ Set.Icc (1 / 4 : ℝ) 1
    · rw [Set.indicator_of_mem ht, abs_of_nonneg (eta2_nonneg t)]
    · rw [Set.indicator_of_notMem ht, eta2_eq_zero (fun h => ht (Set.Ioo_subset_Icc_self h)),
        abs_zero]
  rw [habs, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hii : ∀ a b, 1 / 4 ≤ a → b ≤ 1 → a ≤ b → IntervalIntegrable eta2 volume a b := by
    intro a b ha hb hab
    refine (continuousOn_eta2.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (hii _ _ le_rfl (by norm_num) (by norm_num)) (hii _ _ (by norm_num) le_rfl (by norm_num))]
  have hL : ∫ t in (1 / 4 : ℝ)..1 / 2, eta2 t = 2 * Real.log 2 - 1 := by
    rw [intervalIntegral.integral_congr (g := fun t => 4 * Real.log (4 * t)) fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht; exact eta2_eq_left ht.1 ht.2]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t => Real.log t) (by norm_num : (4:ℝ) ≠ 0),
      integral_log]
    norm_num
    ring
  have hR : ∫ t in (1 / 2 : ℝ)..1, eta2 t = 2 - 2 * Real.log 2 := by
    rw [intervalIntegral.integral_congr (g := fun t => -4 * Real.log t) fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht; exact eta2_eq_right ht.1 ht.2]
    rw [intervalIntegral.integral_const_mul,
      integral_log]
    simp only [Real.log_one, one_div, Real.log_inv]
    ring
  rw [hL, hR]; ring

/-- `η₂(t) = 4 max(log 2 - |log(2 max(t, 1/8))|, 0)` for all `t`. -/
theorem eta2_eq_clamp (t : ℝ) :
    eta2 t = 4 * max (Real.log 2 - |Real.log (2 * max t (1 / 8))|) 0 := by
  rcases le_or_gt t (1 / 8) with ht | ht
  · rw [max_eq_right ht]
    have h1 : Real.log (2 * (1 / 8 : ℝ)) = -(2 * Real.log 2) := by
      rw [show (2 * (1 / 8 : ℝ)) = (2 ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]; push_cast; ring
    have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    rw [h1, abs_neg, abs_of_pos (by linarith), max_eq_right (by linarith)]
    rw [eta2_eq_zero (fun h => by linarith [h.1])]; simp
  · rw [max_eq_left ht.le, eta2, if_pos (by linarith)]

theorem continuous_eta2 : Continuous eta2 := by
  have : eta2 = fun t => 4 * max (Real.log 2 - |Real.log (2 * max t (1 / 8))|) 0 :=
    funext eta2_eq_clamp
  rw [this]
  refine continuous_const.mul (Continuous.max ?_ continuous_const)
  refine continuous_const.sub (Continuous.abs ?_)
  exact (continuous_const.mul (continuous_id.max continuous_const)).log fun t =>
    (mul_pos two_pos (lt_of_lt_of_le (show (0 : ℝ) < 1 / 8 by norm_num) (le_max_right t _))).ne'

theorem hasCompactSupport_eta2 : HasCompactSupport eta2 := by
  refine HasCompactSupport.intro (isCompact_Icc (a := 1 / 4) (b := 1)) fun t ht => ?_
  exact eta2_eq_zero fun h => ht (Set.Ioo_subset_Icc_self h)

theorem monotoneOn_eta2 : MonotoneOn eta2 (Set.Icc (1 / 4) (1 / 2)) := by
  intro s hs t ht hst
  rw [eta2_eq_left hs.1 hs.2, eta2_eq_left ht.1 ht.2]
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (mul_pos (by norm_num) (lt_of_lt_of_le (by norm_num) hs.1))
      (mul_le_mul_of_nonneg_left hst (by norm_num))) (by norm_num)

theorem antitoneOn_eta2 : AntitoneOn eta2 (Set.Icc (1 / 2) 1) := by
  intro s hs t ht hst
  rw [eta2_eq_right hs.1 hs.2, eta2_eq_right ht.1 ht.2]
  have := Real.log_le_log (by linarith [hs.1]) hst
  linarith

/-- The total variation of `η₂` is `|η₂'|₁ = 8 log 2` [H, (6.1)]. -/
theorem eVariationOn_eta2 : eVariationOn eta2 Set.univ = ENNReal.ofReal (8 * Real.log 2) := by
  -- Reduce to `[1/4, 1]` by clamping.
  set φ : ℝ → ℝ := fun t => max (1 / 4) (min t 1)
  have hφ : MonotoneOn φ Set.univ := fun s _ t _ hst => max_le_max le_rfl (min_le_min hst le_rfl)
  have hcomp : eta2 ∘ φ = eta2 := by
    funext t
    simp only [Function.comp, φ]
    rcases le_or_gt t (1 / 4) with h | h
    · rw [min_eq_left (by linarith), max_eq_left h, eta2_eq_zero (fun h' => by linarith [h'.1]),
        eta2_eq_zero (fun h' => by linarith [h'.1])]
    rcases le_or_gt t 1 with h' | h'
    · rw [min_eq_left h', max_eq_right h.le]
    · rw [min_eq_right h'.le, max_eq_right (by norm_num), eta2_eq_zero (fun h'' => by linarith [h''.2]),
        eta2_eq_zero (fun h'' => by linarith [h''.2])]
  have himg : φ '' Set.univ = Set.Icc (1 / 4) 1 := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Icc, φ]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
    · rintro ⟨h1, h2⟩; exact ⟨y, by rw [min_eq_left h2, max_eq_right h1]⟩
  have h1 := eVariationOn.comp_eq_of_monotoneOn eta2 φ hφ
  rw [hcomp, himg] at h1
  rw [h1]
  have hsplit := eVariationOn.Icc_add_Icc eta2 (s := Set.univ) (a := 1 / 4) (b := 1 / 2) (c := 1)
    (by norm_num) (by norm_num) (Set.mem_univ _)
  simp only [Set.univ_inter] at hsplit
  rw [← hsplit]
  have hL := monotoneOn_eta2.eVariationOn_eq (a := 1 / 4) (b := 1 / 2)
    ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  rw [Set.inter_self] at hL
  -- The decreasing half, via `t ↦ 3/2 - t`.
  set ψ : ℝ → ℝ := fun t => 3 / 2 - t
  have hψ : AntitoneOn ψ (Set.Icc (1 / 2) 1) := fun s _ t _ hst => by simp only [ψ]; linarith
  have hR := eVariationOn.comp_eq_of_antitoneOn eta2 ψ hψ
  have himg2 : ψ '' Set.Icc (1 / 2) 1 = Set.Icc (1 / 2) 1 := by
    ext y; simp only [Set.mem_image, Set.mem_Icc, ψ]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; exact ⟨3 / 2 - y, ⟨by linarith, by linarith⟩, by ring⟩
  rw [himg2] at hR
  have hmono : MonotoneOn (eta2 ∘ ψ) (Set.Icc (1 / 2) 1) := by
    intro s hs t ht hst
    simp only [Function.comp, ψ]
    exact antitoneOn_eta2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
  have hR2 := hmono.eVariationOn_eq (a := 1 / 2) (b := 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  rw [Set.inter_self, hR] at hR2
  rw [hL, hR2]
  simp only [Function.comp, ψ]
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have v1 : eta2 (1 / 2) - eta2 (1 / 4) = 4 * Real.log 2 := by
    rw [eta2_eq_left (by norm_num) le_rfl, eta2_eq_left le_rfl (by norm_num)]
    rw [show (4 : ℝ) * (1 / 4) = 1 by norm_num, show (4 : ℝ) * (1 / 2) = 2 by norm_num,
      Real.log_one]; ring
  have v2 : eta2 (3 / 2 - 1) - eta2 (3 / 2 - 1 / 2) = 4 * Real.log 2 := by
    rw [show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num,
      eta2_eq_right le_rfl (by norm_num), eta2_eq_right (by norm_num) le_rfl, Real.log_one,
      one_div, Real.log_inv]; ring
  rw [v1, v2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

end TernaryGoldbach.Helfgott


open Real MeasureTheory FourierTransform Complex Filter
open scoped BigOperators

namespace TernaryGoldbach

theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by
  simp only [e, ofReal_add, mul_add, Complex.exp_add]

theorem e_zero : e 0 = 1 := by simp [e]

theorem continuous_e : Continuous e := by
  unfold e; fun_prop

theorem fourierChar_eq_e (x : ℝ) : (Real.fourierChar x : ℂ) = e x := by
  rw [Real.fourierChar_apply, e]; congr 1; push_cast; ring

theorem fourier_eq_integral_e (f : ℝ → ℂ) (ξ : ℝ) : 𝓕 f ξ = ∫ v, e (-(v * ξ)) * f v := by
  rw [Real.fourier_real_eq]
  simp_rw [Circle.smul_def, fourierChar_eq_e, smul_eq_mul]

theorem integral_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℝ → E)
    {lam : ℝ} (hlam : 0 < lam) (μ : ℝ) : ∫ v, g (lam * v + μ) = lam⁻¹ • ∫ w, g w := by
  rw [Measure.integral_comp_mul_left (fun v => g (v + μ)) lam, integral_add_right_eq_self,
    abs_of_pos (inv_pos.2 hlam)]

theorem fourier_comp_affine (h : ℝ → ℂ) {lam : ℝ} (hlam : 0 < lam) (μ t : ℝ) :
    𝓕 (fun u => h (lam * u + μ)) t = (lam⁻¹ : ℂ) * (e (μ * t / lam) * 𝓕 h (t / lam)) := by
  rw [fourier_eq_integral_e, fourier_eq_integral_e]
  have hfac : ∀ v, e (-(v * t)) * h (lam * v + μ) =
      e (μ * t / lam) * (fun w => e (-(w * (t / lam))) * h w) (lam * v + μ) := by
    intro v; simp only
    rw [← mul_assoc, ← e_add]; congr 2; field_simp; ring
  simp_rw [hfac]
  rw [MeasureTheory.integral_const_mul, integral_comp_affine (fun w => e (-(w * (t / lam))) * h w) hlam,
    Complex.real_smul]
  push_cast; ring

end TernaryGoldbach

namespace TernaryGoldbach.MinorArcs

open TernaryGoldbach.Helfgott

theorem phi_nonneg (t : ℝ) : 0 ≤ phi t := by unfold phi; positivity

theorem integrable_phi : Integrable phi := by
  have := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 2) (by norm_num)
  refine this.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [phi, Real.rpow_two]
  ring_nf

theorem mellinConv_eq_swap (f g : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    mellinConv f g t = ∫ w in Set.Ioi (0:ℝ), f (t / w) * g w / w := by
  unfold mellinConv
  have h1 := integral_comp_rpow_Ioi (fun w => f (t / w) * g w / w) (p := -1) (by norm_num)
  have h2 := integral_comp_mul_left_Ioi (fun r => f r * g (t / r) / r) 0 ht
  rw [mul_zero] at h2
  rw [← h1]
  have h3 : ∫ r in Set.Ioi (0:ℝ), f r * g (t / r) / r =
      ∫ x in Set.Ioi (0:ℝ), t * (f (t * x) * g (t / (t * x)) / (t * x)) := by
    rw [MeasureTheory.integral_const_mul, h2, smul_eq_mul, mul_inv_cancel_left₀ ht.ne']
  rw [h3]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  have e1 : x ^ (-1 - 1 : ℝ) = (x ^ 2)⁻¹ := by
    rw [show (-1 - 1 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hx.le, Real.rpow_natCast]
  simp only [smul_eq_mul, e1, Real.rpow_neg_one, abs_neg, abs_one, one_mul]
  rw [div_inv_eq_mul, show t / (t * x) = x⁻¹ by field_simp]
  field_simp

/-- `η(u) = ∫_0^∞ η₂(u/w) φ(w) dw/w`. -/
noncomputable def etaU (u : ℝ) : ℝ := ∫ w in Set.Ioi (0:ℝ), eta2 (u / w) * phi w / w

theorem etaStar_eq_etaU {t : ℝ} (ht : 0 < t) : etaStar t = etaU (TernaryGoldbach.Helfgott.κ * t) := by
  unfold etaStar etaU
  have hκ : (0:ℝ) < TernaryGoldbach.Helfgott.κ := by
    rw [TernaryGoldbach.Helfgott.κ]; norm_num
  rw [mellinConv_eq_swap _ _ (by positivity)]

end TernaryGoldbach.MinorArcs


/-!
# Moments of `η₂`

`∫ η₂ = 1`, `∫ w^{-1/2} η₂ = 24 − 16√2 ≤ 1.37259`, `∫ w^{-1} η₂ = 4 (log 2)² ≤ 1.92182`,
`∫ w^{-3/2} η₂ = 48 − 32√2 ≤ 2.74517` (all over `w > 0`) — the values used in [H, Cor 9.3.3].
-/

open Real MeasureTheory Set intervalIntegral

namespace TernaryGoldbach.MajorArcs

open TernaryGoldbach.Helfgott (eta2 eta2_eq_left eta2_eq_right eta2_eq_zero continuous_eta2
  integral_abs_eta2)

theorem eta2_nonneg (t : ℝ) : 0 ≤ eta2 t := by
  unfold TernaryGoldbach.Helfgott.eta2; split_ifs <;> positivity

/-- `∫_{r>0} η₂(r) g(r) dr` split into the two explicit pieces. -/
theorem setIntegral_eta2_mul {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (1 / 4) 1)) :
    ∫ r in Ioi 0, eta2 r * g r =
      (∫ r in (1 / 4 : ℝ)..(1 / 2), 4 * Real.log (4 * r) * g r) +
        ∫ r in (1 / 2 : ℝ)..1, -4 * Real.log r * g r := by
  have h1 : ∫ r in Ioi 0, eta2 r * g r = ∫ r in Ioc (1 / 4 : ℝ) 1, eta2 r * g r := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun r (hr : r ∈ Ioc (1 / 4 : ℝ) 1) => mem_Ioi.2 (by linarith [hr.1])) fun r hr => ?_
    rw [eta2_eq_zero (fun h => hr.2 ⟨h.1, h.2.le⟩), zero_mul]
  have hc : ContinuousOn (fun r => eta2 r * g r) (Icc (1 / 4) 1) :=
    continuous_eta2.continuousOn.mul hg
  rw [h1, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
      ((hc.mono (Icc_subset_Icc le_rfl (by norm_num))).intervalIntegrable_of_Icc (by norm_num))
      ((hc.mono (Icc_subset_Icc (by norm_num) le_rfl)).intervalIntegrable_of_Icc (by norm_num))]
  congr 1
  · refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (by norm_num)] at hr
    simp only [eta2_eq_left hr.1 hr.2]
  · refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (by norm_num)] at hr
    simp only [eta2_eq_right hr.1 hr.2]

theorem integrableOn_eta2_mul {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (1 / 4) 1)) :
    IntegrableOn (fun r => eta2 r * g r) (Ioi 0) := by
  have hc : ContinuousOn (fun r => eta2 r * g r) (Icc (1 / 4) 1) :=
    continuous_eta2.continuousOn.mul hg
  have hI : IntegrableOn (fun r => eta2 r * g r) (Icc (1 / 4) 1) := hc.integrableOn_Icc
  refine hI.of_forall_sdiff_eq_zero measurableSet_Ioi fun r hr => ?_
  rw [eta2_eq_zero (fun h' => hr.2 ⟨h'.1.le, h'.2.le⟩), zero_mul]

/-- `∫_{r>0} η₂ = 1`. -/
theorem moment0 : ∫ r in Ioi 0, eta2 r = 1 := by
  rw [← integral_abs_eta2, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun r => (abs_of_nonneg (eta2_nonneg r)).symm)
  · intro r hr
    exact eta2_eq_zero fun h => hr (mem_Ioi.2 (by linarith [h.1]))

theorem hasDerivAt_log_mul {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (fun r => Real.log (c * r)) (1 / r) r := by
  have h : HasDerivAt (fun y => c * y) c r := by simpa using (hasDerivAt_id r).const_mul c
  have := h.log (by positivity : c * r ≠ 0)
  convert this using 1; field_simp

/-- `d/dr [8√r (log(cr) − 2)] = 4 log(cr)/√r`. -/
theorem hasDerivAt_Fhalf {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (fun r => 8 * √r * (Real.log (c * r) - 2)) (4 * Real.log (c * r) * (1 / √r)) r := by
  have hs : (0:ℝ) < √r := Real.sqrt_pos.2 hr
  have hss : √r * √r = r := Real.mul_self_sqrt hr.le
  have h1 := (Real.hasDerivAt_sqrt hr.ne').const_mul 8
  have h2 := (hasDerivAt_log_mul hc hr).sub_const 2
  have h := h1.mul h2
  have hv : 8 * (1 / (2 * √r)) * (Real.log (c * r) - 2) + 8 * √r * (1 / r)
      = 4 * Real.log (c * r) * (1 / √r) := by
    field_simp
    nlinarith [hss]
  rw [hv] at h
  exact h

/-- `d/dr [-8 (log(cr) + 2)/√r] = 4 log(cr)/(r√r)`. -/
theorem hasDerivAt_F3half {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (fun r => -8 * (Real.log (c * r) + 2) / √r)
      (4 * Real.log (c * r) * (1 / (r * √r))) r := by
  have hs : (0:ℝ) < √r := Real.sqrt_pos.2 hr
  have hss : √r * √r = r := Real.mul_self_sqrt hr.le
  have hss2 : √r ^ 2 = r := by rw [sq, hss]
  have h1 := ((hasDerivAt_log_mul hc hr).add_const 2).const_mul (-8)
  have h2 := Real.hasDerivAt_sqrt hr.ne'
  have h := h1.div h2 hs.ne'
  have hv : ((-8 * (1 / r) * √r - -8 * (Real.log (c * r) + 2) * (1 / (2 * √r))) / √r ^ 2)
      = 4 * Real.log (c * r) * (1 / (r * √r)) := by
    have hcomm : Real.log (r * c) = Real.log (c * r) := by rw [mul_comm]
    field_simp
    rw [hss2, hcomm]
    ring
  rw [hv] at h
  exact h

/-- `d/dr [2 (log(cr))²] = 4 log(cr)/r`. -/
theorem hasDerivAt_Fone {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    HasDerivAt (fun r => 2 * Real.log (c * r) ^ 2) (4 * Real.log (c * r) * (1 / r)) r := by
  have h := ((hasDerivAt_log_mul hc hr).pow 2).const_mul 2
  have hv : (2:ℝ) * (((2:ℕ):ℝ) * Real.log (c * r) ^ (2 - 1) * (1 / r))
      = 4 * Real.log (c * r) * (1 / r) := by
    norm_num
    ring
  rw [hv] at h
  exact h

/-- FTC on `[a, b] ⊆ (0, ∞)`. -/
theorem integral_eq_of_deriv {F f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hF : ∀ r, 0 < r → HasDerivAt F (f r) r) (hf : ContinuousOn f (Icc a b)) :
    ∫ r in a..b, f r = F b - F a := by
  refine integral_eq_sub_of_hasDerivAt (fun r hr => hF r ?_) (hf.intervalIntegrable_of_Icc hab)
  rw [uIcc_of_le hab] at hr; linarith [hr.1]

theorem contOn_log_mul {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (fun r => 4 * Real.log (c * r) * g r) (Icc a b) := by
  refine (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).log fun r hr => ?_)).mul hg
  show c * r ≠ 0
  have : 0 < r := by linarith [hr.1]
  positivity

theorem contOn_inv_sqrt {a b : ℝ} (ha : 0 < a) : ContinuousOn (fun r : ℝ => 1 / √r) (Icc a b) :=
  continuousOn_const.div (Real.continuous_sqrt.continuousOn) fun r hr =>
    (Real.sqrt_pos.2 (by linarith [hr.1])).ne'

theorem contOn_inv {a b : ℝ} (ha : 0 < a) : ContinuousOn (fun r : ℝ => 1 / r) (Icc a b) :=
  continuousOn_const.div continuousOn_id fun r hr => ne_of_gt (show (0:ℝ) < r by linarith [hr.1])

theorem contOn_inv_mul_sqrt {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun r : ℝ => 1 / (r * √r)) (Icc a b) :=
  continuousOn_const.div (continuousOn_id.mul Real.continuous_sqrt.continuousOn) fun r hr => by
    have : 0 < r := by linarith [hr.1]
    show r * √r ≠ 0
    positivity

theorem sqrt_half_bounds : (0.70710678 : ℝ) ≤ √(1 / 2) ∧ √(1 / 2) ≤ 0.70710679 := by
  refine ⟨Real.le_sqrt_of_sq_le (by norm_num), ?_⟩
  calc √(1 / 2 : ℝ) ≤ √(0.70710679 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
    _ = 0.70710679 := Real.sqrt_sq (by norm_num)

/-- `∫_{r>0} η₂(r)/√r = 24 − 32/√2 ≤ 1.37259`. -/
theorem moment_half : ∫ r in Ioi 0, eta2 r * (1 / √r) ≤ 1.37259 := by
  rw [setIntegral_eta2_mul (contOn_inv_sqrt (by norm_num))]
  have hL := integral_eq_of_deriv (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num)
    (fun r hr => hasDerivAt_Fhalf (c := 4) (by norm_num) hr)
    (contOn_log_mul (by norm_num) (by norm_num) (contOn_inv_sqrt (by norm_num)))
  have hR := integral_eq_of_deriv (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    (fun r hr => hasDerivAt_Fhalf (c := 1) (by norm_num) hr)
    (contOn_log_mul (by norm_num) (by norm_num) (contOn_inv_sqrt (by norm_num)))
  have eR : ∫ r in (1 / 2 : ℝ)..1, -4 * Real.log r * (1 / √r) =
      -∫ r in (1 / 2 : ℝ)..1, 4 * Real.log (1 * r) * (1 / √r) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext r; rw [one_mul]; ring
  rw [hL, eR, hR]
  simp only [one_mul]
  have e1 : Real.log (4 * (1 / 2 : ℝ)) = Real.log 2 := by norm_num
  have e2 : Real.log (4 * (1 / 4 : ℝ)) = 0 := by norm_num
  have e3 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have e4 : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e1, e2, e3, e4, Real.log_one, Real.sqrt_one]
  obtain ⟨hs1, hs2⟩ := sqrt_half_bounds
  have := Real.log_two_lt_d9
  nlinarith

/-- `∫_{r>0} η₂(r)/r = 4 (log 2)² ≤ 1.92182`. -/
theorem moment_one : ∫ r in Ioi 0, eta2 r * (1 / r) ≤ 1.92182 := by
  rw [setIntegral_eta2_mul (contOn_inv (by norm_num))]
  have hL := integral_eq_of_deriv (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num)
    (fun r hr => hasDerivAt_Fone (c := 4) (by norm_num) hr)
    (contOn_log_mul (by norm_num) (by norm_num) (contOn_inv (by norm_num)))
  have hR := integral_eq_of_deriv (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    (fun r hr => hasDerivAt_Fone (c := 1) (by norm_num) hr)
    (contOn_log_mul (by norm_num) (by norm_num) (contOn_inv (by norm_num)))
  have eR : ∫ r in (1 / 2 : ℝ)..1, -4 * Real.log r * (1 / r) =
      -∫ r in (1 / 2 : ℝ)..1, 4 * Real.log (1 * r) * (1 / r) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext r; rw [one_mul]; ring
  rw [hL, eR, hR]
  simp only [one_mul]
  have e1 : Real.log (4 * (1 / 2 : ℝ)) = Real.log 2 := by norm_num
  have e2 : Real.log (4 * (1 / 4 : ℝ)) = 0 := by norm_num
  have e3 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  rw [e1, e2, e3, Real.log_one]
  have h1 := Real.log_two_lt_d9
  have h2 := Real.log_two_gt_d9
  nlinarith

/-- `∫_{r>0} η₂(r)/(r√r) = 48 − 64/√2 ≤ 2.74517`. -/
theorem moment_3half : ∫ r in Ioi 0, eta2 r * (1 / (r * √r)) ≤ 2.74517 := by
  rw [setIntegral_eta2_mul (contOn_inv_mul_sqrt (by norm_num))]
  have hL := integral_eq_of_deriv (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num)
    (fun r hr => hasDerivAt_F3half (c := 4) (by norm_num) hr)
    (contOn_log_mul (by norm_num) (by norm_num) (contOn_inv_mul_sqrt (by norm_num)))
  have hR := integral_eq_of_deriv (a := 1 / 2) (b := 1) (by norm_num) (by norm_num)
    (fun r hr => hasDerivAt_F3half (c := 1) (by norm_num) hr)
    (contOn_log_mul (by norm_num) (by norm_num) (contOn_inv_mul_sqrt (by norm_num)))
  have eR : ∫ r in (1 / 2 : ℝ)..1, -4 * Real.log r * (1 / (r * √r)) =
      -∫ r in (1 / 2 : ℝ)..1, 4 * Real.log (1 * r) * (1 / (r * √r)) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext r; rw [one_mul]; ring
  rw [hL, eR, hR]
  simp only [one_mul]
  have e1 : Real.log (4 * (1 / 2 : ℝ)) = Real.log 2 := by norm_num
  have e2 : Real.log (4 * (1 / 4 : ℝ)) = 0 := by norm_num
  have e3 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have e4 : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e1, e2, e3, e4, Real.log_one, Real.sqrt_one]
  obtain ⟨hs1, hs2⟩ := sqrt_half_bounds
  have hpos : 0 < √(1 / 2 : ℝ) := by linarith
  have := Real.log_two_lt_d9
  have h3 : -8 * (Real.log 2 + 2) / √(1 / 2 : ℝ) - -8 * (0 + 2) / (1 / 2) +
      -(-8 * (0 + 2) / 1 - -8 * (-Real.log 2 + 2) / √(1 / 2 : ℝ)) =
      48 - 32 / √(1 / 2 : ℝ) := by field_simp; ring
  rw [h3, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
  nlinarith

end TernaryGoldbach.MajorArcs


/-!
# [H, Cor 9.3.3] from [H, Prop 9.3.2]

`η_* = η₂ *_M η` (our `etaU`) with `η(t) = t² e^{-t²/2}`: by (9.59),
`Σ ArithmeticFunction.vonMangoldt(n) χ(n) e(δn/x) η_*(n/x) = ∫_{1/4}^1 S_{η,χ}(δ/x, wx) η₂(w) dw/w`, and Prop 9.3.2 at scale `wx`
(with `δ ↦ δw`) gives the main term `η̂_*(-δ) x` and the error `x ∫ err(δw, wx) η₂(w) dw`, bounded with
the moments of `η₂` (`Eta2Moments.lean`).
-/

open Real Set MeasureTheory FourierTransform Filter
open scoped ArithmeticFunction.vonMangoldt

namespace TernaryGoldbach.MajorArcs

open TernaryGoldbach (e Schar)
open TernaryGoldbach.Helfgott (eta2 phi mellinConv etaStar κ)
open TernaryGoldbach.MinorArcs (etaU etaStar_eq_etaU integrable_phi phi_nonneg)

theorem phiPos_nonneg (t : ℝ) : 0 ≤ phiPos t := by
  unfold phiPos; split_ifs
  · exact phi_nonneg t
  · exact le_rfl

theorem phiPos_le_phi (t : ℝ) : phiPos t ≤ phi t := by
  unfold phiPos; split_ifs
  · exact le_rfl
  · exact phi_nonneg t

theorem measurable_phi : Measurable phi := by
  unfold TernaryGoldbach.Helfgott.phi; fun_prop

theorem measurable_phiPos : Measurable phiPos := by
  unfold phiPos
  exact Measurable.ite measurableSet_Ioi measurable_phi measurable_const

theorem integrable_phiPos : Integrable phiPos := by
  refine integrable_phi.mono' measurable_phiPos.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (phiPos_nonneg t)]
  exact phiPos_le_phi t

theorem eta2_eq_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) : eta2 t = 0 := by
  unfold TernaryGoldbach.Helfgott.eta2; rw [if_neg (not_lt.2 ht)]

/-- `η_*(u) = ∫_{r>0} η₂(r) η(u/r) dr/r` for all `u` (with `η` cut off at `0`). -/
theorem etaU_eq (u : ℝ) : etaU u = ∫ r in Ioi 0, eta2 r * phiPos (u / r) / r := by
  rcases le_or_gt u 0 with hu | hu
  · have h1 : etaU u = 0 := by
      unfold etaU
      rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℝ)) fun w (hw : 0 < w) => by
        simp only [eta2_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hu hw.le), zero_mul,
          zero_div]]
      simp
    rw [h1, setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0:ℝ)) fun r (hr : 0 < r) => by
      unfold phiPos
      rw [if_neg (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hu hr.le))]; simp]
    simp
  · have hκ : (0:ℝ) < κ := by rw [TernaryGoldbach.Helfgott.κ]; norm_num
    have h1 : etaU u = etaStar (u / κ) := by
      rw [etaStar_eq_etaU (by positivity), mul_div_cancel₀ _ hκ.ne']
    rw [h1, etaStar, mul_div_cancel₀ _ hκ.ne', mellinConv]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    unfold phiPos; rw [if_pos (by positivity)]

/-- `η̂_*(s) = ∫_{r>0} η₂(r) η̂(rs) dr`. -/
theorem fourier_etaU (s : ℝ) :
    𝓕 (fun u => (etaU u : ℂ)) s = ∫ r in Ioi 0, (eta2 r : ℂ) * 𝓕 (fun u => (phiPos u : ℂ)) (r * s) := by
  set F : ℝ → ℝ → ℂ := fun u r => e (-(u * s)) * ((eta2 r * phiPos (u / r) / r : ℝ) : ℂ) with hF
  have hmeas : AEStronglyMeasurable (Function.uncurry F)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0:ℝ)))) := by
    refine (Measurable.mul ?_ ?_).aestronglyMeasurable
    · exact (TernaryGoldbach.continuous_e.comp ((continuous_fst.mul continuous_const).neg)).measurable
    · refine Complex.measurable_ofReal.comp ?_
      exact ((TernaryGoldbach.Helfgott.continuous_eta2.measurable.comp measurable_snd).mul
        (measurable_phiPos.comp (measurable_fst.div measurable_snd))).div measurable_snd
  have hnorm : ∀ u, ∀ r, 0 < r → ‖F u r‖ = eta2 r / r * phiPos (u / r) := fun u r hr => by
    simp only [hF, norm_mul, TernaryGoldbach.norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_div, abs_mul, abs_of_nonneg (eta2_nonneg r), abs_of_nonneg (phiPos_nonneg _),
      abs_of_pos hr]; ring
  have hIφ : ∀ r, 0 < r → ∫ u, phiPos (u / r) = r * ∫ u, phiPos u := fun r hr => by
    rw [Measure.integral_comp_div, abs_of_pos hr, smul_eq_mul]
  have hint : Integrable (Function.uncurry F)
      ((volume : Measure ℝ).prod (volume.restrict (Ioi (0:ℝ)))) := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) => ?_)
      refine Integrable.mono' ((integrable_phiPos.comp_div hr.ne').const_mul (eta2 r / r)) ?_
        (Eventually.of_forall fun u => (hnorm u r hr).le)
      refine (Measurable.mul ?_ ?_).aestronglyMeasurable
      · exact (TernaryGoldbach.continuous_e.comp ((continuous_id.mul continuous_const).neg)).measurable
      · exact Complex.measurable_ofReal.comp (show Measurable fun u : ℝ => eta2 r * phiPos (u / r) / r
          from (measurable_const.mul (measurable_phiPos.comp (measurable_id.div_const r))).div_const r)
    · have h : ∀ r ∈ Ioi (0:ℝ), ∫ u, ‖Function.uncurry F (u, r)‖ = eta2 r * ∫ u, phiPos u := by
        intro r (hr : 0 < r)
        simp only [Function.uncurry_apply_pair]
        rw [integral_congr_ae (Eventually.of_forall fun u => hnorm u r hr), MeasureTheory.integral_const_mul,
          hIφ r hr]
        field_simp
      have hI := integrableOn_eta2_mul (g := fun _ => ∫ u, phiPos u) continuousOn_const
      exact hI.congr_fun (fun r hr => (h r hr).symm) measurableSet_Ioi
  have h1 : 𝓕 (fun u => (etaU u : ℂ)) s = ∫ u, ∫ r in Ioi (0:ℝ), F u r := by
    rw [TernaryGoldbach.fourier_eq_integral_e]
    congr 1; ext u
    simp only [hF, etaU_eq u]
    rw [MeasureTheory.integral_const_mul, integral_complex_ofReal]
  rw [h1, integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have e1 : ∫ u, F u r = ((eta2 r / r : ℝ) : ℂ) * ∫ u, e (-(u * s)) * (phiPos (u / r) : ℂ) := by
    rw [← MeasureTheory.integral_const_mul]; congr 1; ext u; simp only [hF]; push_cast; ring
  have e2 : ∫ u, e (-(u * s)) * (phiPos (u / r) : ℂ) = (r : ℂ) * 𝓕 (fun u => (phiPos u : ℂ)) (r * s) := by
    have h := TernaryGoldbach.fourier_comp_affine (fun u => (phiPos u : ℂ)) (inv_pos.2 hr) 0 s
    rw [TernaryGoldbach.fourier_eq_integral_e] at h
    simp only [add_zero, zero_mul, zero_div, TernaryGoldbach.e_zero, one_mul] at h
    rw [show s / r⁻¹ = r * s by field_simp, Complex.ofReal_inv, inv_inv] at h
    rw [← h]; congr 1; ext u; rw [div_eq_inv_mul]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [e1, e2]; push_cast; field_simp


/-! ### Bounds and summability -/

theorem phi_le_two_exp (t : ℝ) : phi t ≤ 2 * Real.exp (-t ^ 2 / 4) := by
  have h1 := Real.add_one_le_exp (t ^ 2 / 4 - 1)
  have h2 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have h3 : Real.exp (t ^ 2 / 4 - 1) = Real.exp (t ^ 2 / 4) * Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  have ht : t ^ 2 ≤ 2 * Real.exp (t ^ 2 / 4) := by
    have : 0 < Real.exp (t ^ 2 / 4) := Real.exp_pos _
    nlinarith
  unfold TernaryGoldbach.Helfgott.phi
  have e : Real.exp (-t ^ 2 / 2) = Real.exp (-t ^ 2 / 4) * Real.exp (-t ^ 2 / 4) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (t ^ 2 / 4) * Real.exp (-t ^ 2 / 4) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [e]
  calc t ^ 2 * (Real.exp (-t ^ 2 / 4) * Real.exp (-t ^ 2 / 4))
      ≤ 2 * Real.exp (t ^ 2 / 4) * (Real.exp (-t ^ 2 / 4) * Real.exp (-t ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_right ht (by positivity)
    _ = 2 * Real.exp (-t ^ 2 / 4) := by
        rw [show 2 * Real.exp (t ^ 2 / 4) * (Real.exp (-t ^ 2 / 4) * Real.exp (-t ^ 2 / 4)) =
          2 * (Real.exp (t ^ 2 / 4) * Real.exp (-t ^ 2 / 4)) * Real.exp (-t ^ 2 / 4) by ring, e2]
        ring

theorem phi_scale_le {n : ℕ} {x r : ℝ} (hx : 0 < x) (hr : 0 < r) (hr1 : r ≤ 1) :
    phi (n / (r * x)) ≤ 2 * Real.exp (-(n / x) ^ 2 / 4) := by
  refine (phi_le_two_exp _).trans ?_
  gcongr
  have h : (n / x : ℝ) ≤ n / (r * x) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by positivity)
    nlinarith
  have h0 : (0 : ℝ) ≤ n / x := by positivity
  nlinarith

theorem summable_gauss {x : ℝ} (hx : 0 < x) :
    Summable fun n : ℕ => ArithmeticFunction.vonMangoldt n * (2 * Real.exp (-(n / x) ^ 2 / 4)) := by
  have h := TernaryGoldbach.Helfgott.summable_vonMangoldt_mul (η := fun t => 2 * Real.exp (-t ^ 2 / 4))
    (C := 2) (c := 1 / 4) (k := 0) hx (by norm_num) fun t _ => by
      rw [abs_of_nonneg (by positivity)]; ring_nf; exact le_rfl
  refine h.congr fun n => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)

theorem summable_phi_terms {X : ℝ} (hX : 0 < X) :
    Summable fun n : ℕ => ‖((ArithmeticFunction.vonMangoldt n * phi (n / X) : ℝ) : ℂ)‖ :=
  TernaryGoldbach.Helfgott.summable_vonMangoldt_mul (C := 1) (c := 1 / 2) (k := 2) hX (by norm_num)
    fun t _ => by
      unfold TernaryGoldbach.Helfgott.phi
      rw [abs_of_nonneg (by positivity)]; ring_nf; exact le_rfl

theorem continuous_fourier_phiPos : Continuous (𝓕 (fun u => (phiPos u : ℂ))) := by
  have hI : Integrable (fun u => (phiPos u : ℂ)) := integrable_phiPos.ofReal
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by fun_prop) hI

theorem norm_fourier_phiPos_le (w : ℝ) : ‖𝓕 (fun u => (phiPos u : ℂ)) w‖ ≤ ∫ u, phiPos u := by
  have hI : Integrable (fun u => (phiPos u : ℂ)) := integrable_phiPos.ofReal
  have hnorm : ∀ v, ‖e (-(v * w)) * (phiPos v : ℂ)‖ = phiPos v := by
    intro v; simp only [norm_mul, TernaryGoldbach.norm_e, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (phiPos_nonneg v)]
  have hI2 : Integrable (fun v : ℝ => e (-(v * w)) * (phiPos v : ℂ)) := by
    refine integrable_phiPos.mono' ?_ (Eventually.of_forall fun v => ?_)
    · exact (Measurable.mul
        ((TernaryGoldbach.continuous_e.comp ((continuous_id.mul continuous_const).neg)).measurable)
        (Complex.measurable_ofReal.comp (measurable_phiPos.comp measurable_id))).aestronglyMeasurable
    · rw [hnorm v]
  rw [TernaryGoldbach.fourier_eq_integral_e]
  calc ‖∫ v, e (-(v * w)) * (phiPos v : ℂ)‖
      ≤ ∫ v, ‖e (-(v * w)) * (phiPos v : ℂ)‖ :=
        MeasureTheory.norm_integral_le_integral_norm (fun v => e (-(v * w)) * (phiPos v : ℂ))
    _ = ∫ v, phiPos v := by
        rw [MeasureTheory.integral_congr_ae (Eventually.of_forall hnorm)]


/-! ### The averaged error term -/

/-- The error term of [H, Cor 9.3.3] as obtained from (9.57) and the `η₂`-moments (we keep the
coefficient `1.578` on the `δ`-exponential, as [H, §9.6] does). -/
noncomputable def err933 (q : ℕ) (T0 δ x : ℝ) : ℝ :=
  T0 * Real.log (q * T0 / (2 * π)) * (6.11 * Real.exp (-0.1598 * T0) + 1.578 * expδ T0 δ) +
    1.37259 * (1.22 * √T0 * Real.log (q * T0) + 5.056 * √T0 + 1.423 * Real.log q + 37.19) / √x +
    (3 * 1.92182 + 11 * |δ|) / x + (Real.log q + 6) * (2.74517 + 6 * 1.37259 * |δ|) / (x * √x)

theorem expδ_nonneg (T0 δ : ℝ) : 0 ≤ expδ T0 δ := by
  unfold expδ; split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem expδ_mono {T0 δ r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) : expδ T0 (δ * r) ≤ expδ T0 δ := by
  unfold expδ
  by_cases hδ : δ = 0
  · simp [hδ]
  · have hδr : δ * r ≠ 0 := mul_ne_zero hδ hr.ne'
    rw [if_neg hδr, if_neg hδ, Real.exp_le_exp]
    have h1 : (π * (δ * r)) ^ 2 ≤ (π * δ) ^ 2 := by
      have : (π * (δ * r)) ^ 2 = (π * δ) ^ 2 * r ^ 2 := by ring
      rw [this]
      have : r ^ 2 ≤ 1 := by nlinarith
      have : 0 ≤ (π * δ) ^ 2 := sq_nonneg _
      nlinarith
    have h0 : 0 < (π * (δ * r)) ^ 2 := by positivity
    have : T0 ^ 2 / (π * δ) ^ 2 ≤ T0 ^ 2 / (π * (δ * r)) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) h0 h1
    rw [mul_div_assoc, mul_div_assoc]
    linarith

/-- `err_{η,χ}(δw, wx)` against the four moments. -/
noncomputable def Er (q : ℕ) (T0 δ x r : ℝ) : ℝ :=
  (T0 * Real.log (q * T0 / (2 * π)) * (6.11 * Real.exp (-0.1598 * T0) + 1.578 * expδ T0 δ) +
      11 * |δ| / x) +
    ((1.22 * √T0 * Real.log (q * T0) + 5.056 * √T0 + 1.423 * Real.log q + 37.19) / √x +
      (Real.log q + 6) * (6 * |δ|) / (x * √x)) * (1 / √r) +
    3 / x * (1 / r) + (Real.log q + 6) / (x * √x) * (1 / (r * √r))

theorem log_nonneg_of {q : ℕ} (hq : 1 ≤ q) {T0 : ℝ} (hT0 : 50 ≤ T0) :
    0 ≤ Real.log (q * T0 / (2 * π)) ∧ 0 ≤ Real.log (q * T0) ∧ 0 ≤ Real.log q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hpi := Real.pi_lt_d2
  refine ⟨Real.log_nonneg ?_, Real.log_nonneg (by nlinarith), Real.log_nonneg hq'⟩
  rw [le_div_iff₀ (by positivity)]; nlinarith

theorem err932_le_Er {q : ℕ} (hq : 1 ≤ q) {T0 : ℝ} (hT0 : 50 ≤ T0) {δ x r : ℝ} (hx : 0 < x)
    (hr : 0 < r) (hr1 : r ≤ 1) : err932 q T0 (δ * r) (r * x) ≤ Er q T0 δ x r := by
  obtain ⟨hL1, hL2, hL3⟩ := log_nonneg_of hq hT0
  have hT : 0 ≤ T0 := by linarith
  have h1 : T0 * Real.log (q * T0 / (2 * π)) * (6.11 * Real.exp (-0.1598 * T0) + 1.578 * expδ T0 (δ * r)) ≤
      T0 * Real.log (q * T0 / (2 * π)) * (6.11 * Real.exp (-0.1598 * T0) + 1.578 * expδ T0 δ) := by
    have := expδ_mono (T0 := T0) (δ := δ) hr hr1
    have : 0 ≤ T0 * Real.log (q * T0 / (2 * π)) := mul_nonneg hT hL1
    gcongr
  have hsr : 0 < √r := Real.sqrt_pos.2 hr
  have hsx : 0 < √x := Real.sqrt_pos.2 hx
  have hsrx : √(r * x) = √r * √x := Real.sqrt_mul hr.le x
  have hab : |δ * r| = |δ| * r := by rw [abs_mul, abs_of_pos hr]
  unfold err932 Er
  rw [hsrx, hab]
  have e : (1.22 * √T0 * Real.log (q * T0) + 5.056 * √T0 + 1.423 * Real.log q + 37.19) / (√r * √x) +
      (3 + 11 * (|δ| * r)) / (r * x) + (Real.log q + 6) * (1 + 6 * (|δ| * r)) / (r * x * (√r * √x)) =
      11 * |δ| / x + ((1.22 * √T0 * Real.log (q * T0) + 5.056 * √T0 + 1.423 * Real.log q + 37.19) / √x +
        (Real.log q + 6) * (6 * |δ|) / (x * √x)) * (1 / √r) +
      3 / x * (1 / r) + (Real.log q + 6) / (x * √x) * (1 / (r * √r)) := by
    have hrr : √r * √r = r := Real.mul_self_sqrt hr.le
    field_simp
    nlinarith [hrr]
  linarith

theorem continuousOn_Er (q : ℕ) (T0 δ x : ℝ) :
    ContinuousOn (Er q T0 δ x) (Icc (1 / 4) 1) := by
  unfold Er
  refine ((continuousOn_const.add (continuousOn_const.mul (contOn_inv_sqrt (by norm_num)))).add
    (continuousOn_const.mul (contOn_inv (by norm_num)))).add
    (continuousOn_const.mul (contOn_inv_mul_sqrt (by norm_num)))

theorem integral_eta2_Er_le {q : ℕ} (hq : 1 ≤ q) {T0 : ℝ} (hT0 : 50 ≤ T0) {δ x : ℝ} (hx : 0 < x) :
    ∫ r in Ioi 0, eta2 r * Er q T0 δ x r ≤ err933 q T0 δ x := by
  obtain ⟨hL1, hL2, hL3⟩ := log_nonneg_of hq hT0
  set c0 := T0 * Real.log (q * T0 / (2 * π)) * (6.11 * Real.exp (-0.1598 * T0) + 1.578 * expδ T0 δ) +
      11 * |δ| / x
  set c1 := (1.22 * √T0 * Real.log (q * T0) + 5.056 * √T0 + 1.423 * Real.log q + 37.19) / √x +
      (Real.log q + 6) * (6 * |δ|) / (x * √x)
  set c2 := 3 / x
  set c3 := (Real.log q + 6) / (x * √x)
  have hI0 := integrableOn_eta2_mul (g := fun _ => (1 : ℝ)) continuousOn_const
  have hI1 := integrableOn_eta2_mul (g := fun r => 1 / √r) (contOn_inv_sqrt (by norm_num))
  have hI2 := integrableOn_eta2_mul (g := fun r => 1 / r) (contOn_inv (by norm_num))
  have hI3 := integrableOn_eta2_mul (g := fun r => 1 / (r * √r)) (contOn_inv_mul_sqrt (by norm_num))
  have e : (fun r => eta2 r * Er q T0 δ x r) = fun r =>
      ((c0 * (eta2 r * 1) + c1 * (eta2 r * (1 / √r))) + c2 * (eta2 r * (1 / r))) +
        c3 * (eta2 r * (1 / (r * √r))) := by
    funext r; unfold Er; ring
  have hA : IntegrableOn (fun r => c0 * (eta2 r * 1) + c1 * (eta2 r * (1 / √r))) (Ioi 0) :=
    (hI0.const_mul c0).add (hI1.const_mul c1)
  have hB : IntegrableOn (fun r => c0 * (eta2 r * 1) + c1 * (eta2 r * (1 / √r)) +
      c2 * (eta2 r * (1 / r))) (Ioi 0) := hA.add (hI2.const_mul c2)
  rw [e, integral_add hB (hI3.const_mul c3), integral_add hA (hI2.const_mul c2),
    integral_add (hI0.const_mul c0) (hI1.const_mul c1), MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  simp only [mul_one]
  rw [moment0]
  have m1 := moment_half
  have m2 := moment_one
  have m3 := moment_3half
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hc3 : 0 ≤ c3 := by positivity
  have := mul_le_mul_of_nonneg_left m1 hc1
  have := mul_le_mul_of_nonneg_left m2 hc2
  have := mul_le_mul_of_nonneg_left m3 hc3
  have hfin : c0 * 1 + c1 * 1.37259 + c2 * 1.92182 + c3 * 2.74517 = err933 q T0 δ x := by
    simp only [c0, c1, c2, c3]; unfold err933; field_simp; ring
  linarith


/-! ## The error for `q ≥ 2` -/

open TernaryGoldbach.Explicit (E0b E1b E2b Vb errZ E2g E1g Z3g BPz2 Vz EB EA rhoB rhoA)

/-- `errZ(T₀, δr, rx)` against the moments (`q = 1`). -/
noncomputable def ErZ (T0 δ x r : ℝ) : ℝ :=
  E2g BPz2 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) +
    E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) / √x * (1 / √r) +
    112 * Z3g BPz2 0 / x * (1 / r) + Vz δ / (2 * π * (x * √x)) * (1 / (r * √r))

theorem errZ_le_ErZ {T0 δ : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0) {x r : ℝ} (hx : 0 < x) (hr : 0 < r)
    (hr1 : r ≤ 1) : errZ T0 (δ * r) (r * x) ≤ ErZ T0 δ x r := by
  unfold errZ ErZ
  have hT00 : 0 < T0 := by linarith [le_max_right (10 * π * |δ|) 50]
  have h10 : 10 * π * |δ| ≤ T0 := (le_max_left _ _).trans hT0
  have hE2 := Explicit.E2z_mono hT00 hr hr1 h10
  have hV := Explicit.Vz_mono (δ := δ) hr hr1
  have hsr : √(r * x) = √r * √x := Real.sqrt_mul hr.le x
  have hsr0 : 0 < √r := Real.sqrt_pos.2 hr
  have hsx0 : 0 < √x := Real.sqrt_pos.2 hx
  rw [hsr]
  have e1 : E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) / (√r * √x) =
      E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) / √x * (1 / √r) := by field_simp
  have e2 : 112 * Z3g BPz2 0 / (r * x) = 112 * Z3g BPz2 0 / x * (1 / r) := by field_simp
  have e3 : Vz (δ * r) / (2 * π * (r * x * (√r * √x))) ≤
      Vz δ / (2 * π * (x * √x)) * (1 / (r * √r)) := by
    rw [show Vz δ / (2 * π * (x * √x)) * (1 / (r * √r)) = Vz δ / (2 * π * (r * x * (√r * √x))) by
      field_simp]
    exact div_le_div_of_nonneg_right hV (by positivity)
  rw [e1, e2]; linarith

/-- `err_new(q, T₀, δr, rx)` against the moments. -/
noncomputable def ErNew (q : ℕ) (T0 δ x r : ℝ) : ℝ :=
  E2b q T0 δ + E1b q T0 / √x * (1 / √r) + E0b q / x * (1 / r) +
    Vb q δ / (2 * π * (x * √x)) * (1 / (r * √r))

noncomputable def ErN (q : ℕ) (T0 δ x r : ℝ) : ℝ := if q = 1 then ErZ T0 δ x r else ErNew q T0 δ x r

theorem errNew_le_ErNew {q : ℕ} [NeZero q] {T0 δ : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0) {x r : ℝ}
    (hx : 0 < x) (hr : 0 < r) (hr1 : r ≤ 1) : errNew q T0 (δ * r) (r * x) ≤ ErNew q T0 δ x r := by
  unfold errNew ErNew
  have hT00 : 0 < T0 := by linarith [le_max_right (10 * π * |δ|) 50]
  have h10 : 10 * π * |δ| ≤ T0 := (le_max_left _ _).trans hT0
  have hE2 := Explicit.E2b_mono (N := q) hT00 hr hr1 h10
  have hV := Explicit.Vb_mono (N := q) (δ := δ) hr hr1
  have hsr : √(r * x) = √r * √x := Real.sqrt_mul hr.le x
  have hsr0 : 0 < √r := Real.sqrt_pos.2 hr
  have hsx0 : 0 < √x := Real.sqrt_pos.2 hx
  rw [hsr]
  have e1 : E1b q T0 / (√r * √x) = E1b q T0 / √x * (1 / √r) := by field_simp
  have e2 : E0b q / (r * x) = E0b q / x * (1 / r) := by field_simp
  have e3 : Vb q (δ * r) / (2 * π * (r * x * (√r * √x))) ≤
      Vb q δ / (2 * π * (x * √x)) * (1 / (r * √r)) := by
    rw [show Vb q δ / (2 * π * (x * √x)) * (1 / (r * √r)) = Vb q δ / (2 * π * (r * x * (√r * √x))) by
      field_simp]
    exact div_le_div_of_nonneg_right hV (by positivity)
  rw [e1, e2]; linarith

theorem err932N_le_ErN {q : ℕ} [NeZero q] {T0 δ : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0) {x r : ℝ}
    (hx : 0 < x) (hr : 0 < r) (hr1 : r ≤ 1) : err932N q T0 (δ * r) (r * x) ≤ ErN q T0 δ x r := by
  unfold err932N ErN
  split_ifs with h
  · exact errZ_le_ErZ hT0 hx hr hr1
  · exact errNew_le_ErNew hT0 hx hr hr1

theorem continuousOn_ErN (q : ℕ) (T0 δ x : ℝ) : ContinuousOn (ErN q T0 δ x) (Icc (1 / 4) 1) := by
  unfold ErN
  split_ifs
  · unfold ErZ
    exact ((continuousOn_const.add (continuousOn_const.mul (contOn_inv_sqrt (by norm_num)))).add
      (continuousOn_const.mul (contOn_inv (by norm_num)))).add
      (continuousOn_const.mul (contOn_inv_mul_sqrt (by norm_num)))
  · unfold ErNew
    exact ((continuousOn_const.add (continuousOn_const.mul (contOn_inv_sqrt (by norm_num)))).add
      (continuousOn_const.mul (contOn_inv (by norm_num)))).add
      (continuousOn_const.mul (contOn_inv_mul_sqrt (by norm_num)))

/-- The averaged error for `q ≥ 2`. -/
noncomputable def err933New (q : ℕ) (T0 δ x : ℝ) : ℝ :=
  E2b q T0 δ + 1.37259 * E1b q T0 / √x + 1.92182 * E0b q / x +
    2.74517 * Vb q δ / (2 * π * (x * √x))

/-- The averaged error for `q = 1`. -/
noncomputable def err933Z (T0 δ x : ℝ) : ℝ :=
  E2g BPz2 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ) +
    1.37259 * E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) / √x +
    1.92182 * (112 * Z3g BPz2 0) / x + 2.74517 * Vz δ / (2 * π * (x * √x))

/-- The error of `cor_9_3_3`. -/
noncomputable def err933N (q : ℕ) (T0 δ x : ℝ) : ℝ :=
  if q = 1 then err933Z T0 δ x else err933New q T0 δ x

theorem integral_eta2_ErZ_le (T0 δ : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ r in Ioi 0, eta2 r * ErZ T0 δ x r ≤ err933Z T0 δ x := by
  set c0 := E2g BPz2 10 T0 (EB T0) (EA T0 δ) rhoB (rhoA δ)
  set c1 := E1g BPz2 T0 (2 * π * 0.6647) (2 * π * 0.1707) / √x
  set c2 := 112 * Z3g BPz2 0 / x
  set c3 := Vz δ / (2 * π * (x * √x))
  have hI0 := integrableOn_eta2_mul (g := fun _ => (1 : ℝ)) continuousOn_const
  have hI1 := integrableOn_eta2_mul (g := fun r => 1 / √r) (contOn_inv_sqrt (by norm_num))
  have hI2 := integrableOn_eta2_mul (g := fun r => 1 / r) (contOn_inv (by norm_num))
  have hI3 := integrableOn_eta2_mul (g := fun r => 1 / (r * √r)) (contOn_inv_mul_sqrt (by norm_num))
  have e : (fun r => eta2 r * ErZ T0 δ x r) = fun r =>
      ((c0 * (eta2 r * 1) + c1 * (eta2 r * (1 / √r))) + c2 * (eta2 r * (1 / r))) +
        c3 * (eta2 r * (1 / (r * √r))) := by
    funext r; unfold ErZ; ring
  have hA : IntegrableOn (fun r => c0 * (eta2 r * 1) + c1 * (eta2 r * (1 / √r))) (Ioi 0) :=
    (hI0.const_mul c0).add (hI1.const_mul c1)
  have hB : IntegrableOn (fun r => c0 * (eta2 r * 1) + c1 * (eta2 r * (1 / √r)) +
      c2 * (eta2 r * (1 / r))) (Ioi 0) := hA.add (hI2.const_mul c2)
  rw [e, integral_add hB (hI3.const_mul c3), integral_add hA (hI2.const_mul c2),
    integral_add (hI0.const_mul c0) (hI1.const_mul c1), MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  simp only [mul_one]
  rw [moment0]
  have m1 := moment_half
  have m2 := moment_one
  have m3 := moment_3half
  have hc1 : 0 ≤ c1 := div_nonneg (Explicit.E1z_nonneg T0) (Real.sqrt_nonneg _)
  have hc2 : 0 ≤ c2 := div_nonneg (mul_nonneg (by norm_num) Explicit.Z3z_nonneg) hx.le
  have hc3 : 0 ≤ c3 := div_nonneg (Explicit.Vz_nonneg δ) (by positivity)
  have := mul_le_mul_of_nonneg_left m1 hc1
  have := mul_le_mul_of_nonneg_left m2 hc2
  have := mul_le_mul_of_nonneg_left m3 hc3
  have hfin : c0 * 1 + c1 * 1.37259 + c2 * 1.92182 + c3 * 2.74517 = err933Z T0 δ x := by
    simp only [c0, c1, c2, c3]; unfold err933Z; ring
  linarith

theorem integral_eta2_ErNew_le (q : ℕ) [NeZero q] (T0 δ : ℝ) {x : ℝ} (hx : 0 < x) :
    ∫ r in Ioi 0, eta2 r * ErNew q T0 δ x r ≤ err933New q T0 δ x := by
  set c0 := E2b q T0 δ
  set c1 := E1b q T0 / √x
  set c2 := E0b q / x
  set c3 := Vb q δ / (2 * π * (x * √x))
  have hI0 := integrableOn_eta2_mul (g := fun _ => (1 : ℝ)) continuousOn_const
  have hI1 := integrableOn_eta2_mul (g := fun r => 1 / √r) (contOn_inv_sqrt (by norm_num))
  have hI2 := integrableOn_eta2_mul (g := fun r => 1 / r) (contOn_inv (by norm_num))
  have hI3 := integrableOn_eta2_mul (g := fun r => 1 / (r * √r)) (contOn_inv_mul_sqrt (by norm_num))
  have e : (fun r => eta2 r * ErNew q T0 δ x r) = fun r =>
      ((c0 * (eta2 r * 1) + c1 * (eta2 r * (1 / √r))) + c2 * (eta2 r * (1 / r))) +
        c3 * (eta2 r * (1 / (r * √r))) := by
    funext r; unfold ErNew; ring
  have hA : IntegrableOn (fun r => c0 * (eta2 r * 1) + c1 * (eta2 r * (1 / √r))) (Ioi 0) :=
    (hI0.const_mul c0).add (hI1.const_mul c1)
  have hB : IntegrableOn (fun r => c0 * (eta2 r * 1) + c1 * (eta2 r * (1 / √r)) +
      c2 * (eta2 r * (1 / r))) (Ioi 0) := hA.add (hI2.const_mul c2)
  rw [e, integral_add hB (hI3.const_mul c3), integral_add hA (hI2.const_mul c2),
    integral_add (hI0.const_mul c0) (hI1.const_mul c1), MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  simp only [mul_one]
  rw [moment0]
  have m1 := moment_half
  have m2 := moment_one
  have m3 := moment_3half
  have hc1 : 0 ≤ c1 := div_nonneg (Explicit.E1b_nonneg q T0) (Real.sqrt_nonneg _)
  have hc2 : 0 ≤ c2 := div_nonneg (Explicit.E0b_nonneg q) hx.le
  have hc3 : 0 ≤ c3 := div_nonneg (Explicit.Vb_nonneg q δ) (by positivity)
  have := mul_le_mul_of_nonneg_left m1 hc1
  have := mul_le_mul_of_nonneg_left m2 hc2
  have := mul_le_mul_of_nonneg_left m3 hc3
  have hfin : c0 * 1 + c1 * 1.37259 + c2 * 1.92182 + c3 * 2.74517 = err933New q T0 δ x := by
    simp only [c0, c1, c2, c3]; unfold err933New; ring
  linarith

theorem integral_eta2_ErN_le {q : ℕ} [NeZero q] {T0 : ℝ} (_hT0 : 50 ≤ T0) (δ : ℝ) {x : ℝ}
    (hx : 0 < x) : ∫ r in Ioi 0, eta2 r * ErN q T0 δ x r ≤ err933N q T0 δ x := by
  unfold ErN err933N
  split_ifs with h
  · exact integral_eta2_ErZ_le T0 δ hx
  · exact integral_eta2_ErNew_le q T0 δ hx

theorem continuous_phi : Continuous phi := by
  unfold TernaryGoldbach.Helfgott.phi; fun_prop

theorem eta2_div_nonneg (r : ℝ) : 0 ≤ eta2 r / r := by
  rcases le_or_gt r 0 with h | h
  · rw [eta2_eq_zero_of_nonpos h, zero_div]
  · exact div_nonneg (eta2_nonneg r) h.le

theorem mem_Ioo_of_eta2_ne {r : ℝ} (h : eta2 r ≠ 0) : r ∈ Ioo (1 / 4 : ℝ) 1 := by
  by_contra h'; exact h (TernaryGoldbach.Helfgott.eta2_eq_zero h')

/-- **[H, Cor 9.3.3]** (error `err933N`: [H]'s for `q = 1`, ours for `q ≥ 2`), from [H, Prop 9.3.2]
by averaging over `η₂` (9.59). Let `η_* = η₂ *_M η`,
`η(t) = t² e^{-t²/2}`, `x ≥ 4`, `χ` primitive mod `q`, GRH for `L(s, χ)` up to `T₀ ≥ max(10π|δ|, 50)`.
Then `Σ ArithmeticFunction.vonMangoldt(n) χ(n) e(δn/x) η_*(n/x) = [q = 1] η̂_*(-δ) x + O*(err933) x`. -/
theorem cor_9_3_3 {x : ℝ} (hx : 4 ≤ x) (δ : ℝ) {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {T0 : ℝ} (hT0 : max (10 * π * |δ|) 50 ≤ T0) (hG : GRHUpTo χ T0) :
    ‖Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / x) : ℝ) : ℂ)) (δ / x) -
        (if q = 1 then 𝓕 (fun u => (etaU u : ℂ)) (-δ) * x else 0)‖ ≤ err933N q T0 δ x * x := by
  have hx0 : 0 < x := by linarith
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hT50 : 50 ≤ T0 := (le_max_right _ _).trans hT0
  set μ : Measure ℝ := volume.restrict (Ioi (0:ℝ)) with hμ
  set w : ℝ → ℝ := fun r => eta2 r / r with hw
  set M : ℝ → ℂ := fun r => if q = 1 then
    𝓕 (fun u => (phiPos u : ℂ)) (-(δ * r)) * ((r * x : ℝ) : ℂ) else 0 with hM
  set A : ℝ → ℂ := fun r => Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * phi (n / (r * x)) : ℝ) : ℂ)) (δ / x) with hA
  set G : ℝ → ℂ := fun r => (w r : ℂ) * M r with hGdef
  set term : ℕ → ℝ → ℂ := fun n r =>
    (w r : ℂ) * (((ArithmeticFunction.vonMangoldt n * phi (n / (r * x)) : ℝ) : ℂ) * χ (n : ZMod q) * e (n * (δ / x))) with hterm
  set F : ℕ → ℝ → ℂ := fun n r => term n r - if n = 0 then G r else 0 with hF
  set f : ℝ → ℂ := fun r => (w r : ℂ) * (A r - M r) with hf
  set C : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n * (2 * Real.exp (-(n / x) ^ 2 / 4)) with hC
  have hsg := summable_gauss hx0
  have hC0 : 0 ≤ C := tsum_nonneg fun n =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  set Iφ : ℝ := ∫ u, phiPos u with hIφ
  -- continuity on `(0, ∞)`
  have hwc : ContinuousOn w (Ioi 0) :=
    TernaryGoldbach.Helfgott.continuous_eta2.continuousOn.div continuousOn_id
      fun r (hr : 0 < r) => hr.ne'
  have hMc : ContinuousOn M (Ioi 0) := by
    simp only [hM]
    split_ifs
    · exact ((continuous_fourier_phiPos.comp (continuous_const.mul continuous_id).neg).mul
        (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))).continuousOn
    · exact continuousOn_const
  have hGc : ContinuousOn G (Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn hwc).mul hMc
  have hnormG : ∀ r, 0 < r → ‖G r‖ ≤ eta2 r * (x * Iφ) := by
    intro r hr
    show ‖((eta2 r / r : ℝ) : ℂ) * M r‖ ≤ _
    simp only [hM, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (eta2_div_nonneg r)]
    split_ifs
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r * x)]
      have := norm_fourier_phiPos_le (-(δ * r))
      calc eta2 r / r * (‖𝓕 (fun u => (phiPos u : ℂ)) (-(δ * r))‖ * (r * x))
          ≤ eta2 r / r * (Iφ * (r * x)) := by
            gcongr
            · exact eta2_div_nonneg r
          _ = eta2 r * (x * Iφ) := by field_simp
    · simp only [norm_zero, mul_zero]
      exact mul_nonneg (eta2_nonneg r) (mul_nonneg hx0.le (integral_nonneg phiPos_nonneg))
  have hGint : Integrable G μ := by
    refine Integrable.mono' (integrableOn_eta2_mul (g := fun _ => x * Iφ) continuousOn_const)
      (hGc.aestronglyMeasurable measurableSet_Ioi) ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr => hnormG r hr)
  -- the dominating functions
  set bnd : ℕ → ℝ → ℝ := fun n r =>
    w r * (ArithmeticFunction.vonMangoldt n * (2 * Real.exp (-(n / x) ^ 2 / 4))) + (if n = 0 then ‖G r‖ else 0) with hbnd
  have hterm0 : ∀ r, term 0 r = 0 := fun r => by simp [hterm]
  have hnorm_term : ∀ n, ∀ r, 0 < r → ‖term n r‖ ≤ w r * (ArithmeticFunction.vonMangoldt n * (2 * Real.exp (-(n / x) ^ 2 / 4))) := by
    intro n r hr
    have hχ1 : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    show ‖((eta2 r / r : ℝ) : ℂ) * (((ArithmeticFunction.vonMangoldt n * phi (n / (r * x)) : ℝ) : ℂ) * χ (n : ZMod q) *
      e (n * (δ / x)))‖ ≤ eta2 r / r * (ArithmeticFunction.vonMangoldt n * (2 * Real.exp (-(n / x) ^ 2 / 4)))
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, TernaryGoldbach.norm_e, mul_one, abs_of_nonneg (eta2_div_nonneg r),
      abs_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (phi_nonneg _))]
    by_cases hη : eta2 r = 0
    · simp [hη]
    · have hr1 := (mem_Ioo_of_eta2_ne hη).2.le
      have hph := phi_scale_le (n := n) hx0 hr hr1
      have hArithmeticFunction.vonMangoldt := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      have hw0 := eta2_div_nonneg r
      have hp0 := phi_nonneg (n / (r * x))
      calc eta2 r / r * (ArithmeticFunction.vonMangoldt n * phi (n / (r * x)) * ‖χ (n : ZMod q)‖)
          ≤ eta2 r / r * (ArithmeticFunction.vonMangoldt n * (2 * Real.exp (-(n / x) ^ 2 / 4)) * 1) := by gcongr
        _ = _ := by ring
  have hphic : ∀ n : ℕ, ContinuousOn (fun r : ℝ => phi (n / (r * x))) (Ioi 0) := fun n =>
    continuous_phi.comp_continuousOn (continuousOn_const.div (continuousOn_id.mul continuousOn_const)
      fun r (hr : 0 < r) => mul_ne_zero hr.ne' hx0.ne')
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) μ := by
    intro n
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have h1 : ContinuousOn (term n) (Ioi 0) :=
      (Complex.continuous_ofReal.comp_continuousOn hwc).mul
        (((Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul (hphic n))).mul
          continuousOn_const).mul continuousOn_const)
    refine h1.sub ?_
    by_cases hn : n = 0
    · simp only [hn, ite_true]; exact hGc
    · simp only [hn, ite_false]; exact continuousOn_const
  have h_bound : ∀ n, ∀ᵐ r ∂μ, ‖F n r‖ ≤ bnd n r := by
    intro n
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) => ?_)
    by_cases hn : n = 0
    · subst hn
      simp only [hF, hbnd, hterm0, ite_true, zero_sub, norm_neg, Nat.cast_zero,
        ArithmeticFunction.map_zero, zero_mul, mul_zero, zero_add, le_refl]
    · simp only [hF, hbnd, hn, ite_false, sub_zero, add_zero]
      exact hnorm_term n r hr
  have bound_summable : ∀ᵐ r ∂μ, Summable fun n => bnd n r :=
    Eventually.of_forall fun r => (hsg.mul_left (w r)).add (hasSum_ite_eq 0 ‖G r‖).summable
  have htsum : ∀ r, ∑' n, bnd n r = w r * C + ‖G r‖ := fun r => by
    simp only [hbnd]
    rw [(hsg.mul_left (w r)).tsum_add (hasSum_ite_eq 0 ‖G r‖).summable, tsum_mul_left, tsum_ite_eq]
  have bound_integrable : Integrable (fun r => ∑' n, bnd n r) μ := by
    simp only [htsum]
    refine Integrable.add ?_ hGint.norm
    have h := integrableOn_eta2_mul (g := fun r => C * (1 / r)) (continuousOn_const.mul (contOn_inv (by norm_num)))
    refine h.congr_fun (fun r _ => ?_) measurableSet_Ioi
    change eta2 r * (C * (1 / r)) = (eta2 r / r) * C
    ring
  have h_lim : ∀ᵐ r ∂μ, HasSum (fun n => F n r) (f r) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) => ?_)
    have hsum : Summable fun n : ℕ => ((ArithmeticFunction.vonMangoldt n * phi (n / (r * x)) : ℝ) : ℂ) * χ (n : ZMod q) *
        e (n * (δ / x)) := by
      refine (summable_phi_terms (X := r * x) (by positivity)).of_norm_bounded fun n => ?_
      rw [norm_mul, norm_mul, TernaryGoldbach.norm_e, mul_one]
      exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
    have h1 : HasSum (fun n => term n r) ((w r : ℂ) * A r) := hsum.hasSum.mul_left (w r : ℂ)
    have h2 := h1.sub (hasSum_ite_eq 0 (G r))
    have hFn : (fun n => F n r) = fun n => term n r - if n = 0 then G r else 0 := by
      funext n; rw [hF]
    have hfr : f r = (w r : ℂ) * A r - G r := by
      rw [hf]; simp only [hGdef]; ring
    rw [hFn, hfr]
    exact h2
  have hS := hasSum_integral_of_dominated_convergence bnd hFmeas h_bound bound_summable
    bound_integrable h_lim
  -- the integrals of the `F n`
  have hIF : ∀ n, ∫ r, F n r ∂μ = ((ArithmeticFunction.vonMangoldt n * etaU (n / x) : ℝ) : ℂ) * χ (n : ZMod q) * e (n * (δ / x)) -
      if n = 0 then ∫ r, G r ∂μ else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [hF, hterm0, zero_sub, ite_true, MeasureTheory.integral_neg, Nat.cast_zero,
        ArithmeticFunction.map_zero, zero_mul, Complex.ofReal_zero, zero_sub]
    · simp only [hF, hn, ite_false, sub_zero]
      have e1 : ∀ r, term n r = ((w r * (ArithmeticFunction.vonMangoldt n * phi (n / (r * x))) : ℝ) : ℂ) *
          (χ (n : ZMod q) * e (n * (δ / x))) := fun r => by simp only [hterm]; push_cast; ring
      simp only [e1]
      rw [MeasureTheory.integral_mul_const, integral_complex_ofReal]
      have e2 : ∫ r, w r * (ArithmeticFunction.vonMangoldt n * phi (n / (r * x))) ∂μ = ArithmeticFunction.vonMangoldt n * etaU (n / x) := by
        rw [etaU_eq, ← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
        have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
        have : phiPos (n / x / r) = phi (n / (r * x)) := by
          unfold phiPos; rw [if_pos (by positivity)]; congr 1; field_simp
        simp only [hw, this]; ring
      rw [e2]; push_cast; ring
  have hc : HasSum (fun n : ℕ => ((ArithmeticFunction.vonMangoldt n * etaU (n / x) : ℝ) : ℂ) * χ (n : ZMod q) * e (n * (δ / x)))
      (∫ r, f r ∂μ + ∫ r, G r ∂μ) := by
    have := (hS.add (hasSum_ite_eq 0 (∫ r, G r ∂μ)))
    simp only [hIF, sub_add_cancel] at this
    exact this
  have hSchar : Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / x) : ℝ) : ℂ)) (δ / x) =
      ∫ r, f r ∂μ + ∫ r, G r ∂μ := hc.tsum_eq
  -- the main term
  have hIG : ∫ r, G r ∂μ = if q = 1 then 𝓕 (fun u => (etaU u : ℂ)) (-δ) * x else 0 := by
    by_cases h1 : q = 1
    · rw [if_pos h1, fourier_etaU, ← MeasureTheory.integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      simp only [hGdef, hM, hw, if_pos h1]
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      rw [show -(δ * r) = r * -δ by ring]
      push_cast; field_simp
    · rw [if_neg h1]
      simp only [hGdef, hM, if_neg h1, mul_zero, MeasureTheory.integral_zero]
  -- the bound
  have hB : Integrable (fun r => x * (eta2 r * ErN q T0 δ x r)) μ :=
    (integrableOn_eta2_mul (continuousOn_ErN q T0 δ x)).const_mul x
  have hpt : ∀ᵐ r ∂μ, ‖f r‖ ≤ x * (eta2 r * ErN q T0 δ x r) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r (hr : 0 < r) => ?_)
    by_cases hη : eta2 r = 0
    · simp [hf, hw, hη]
    · obtain ⟨hr4, hr1⟩ := mem_Ioo_of_eta2_ne hη
      have hT0' : max (10 * π * |δ * r|) 50 ≤ T0 := by
        refine le_trans (max_le_max ?_ le_rfl) hT0
        rw [abs_mul, abs_of_pos hr]
        have h0 : 0 ≤ 10 * π * |δ| := by have := Real.pi_pos; positivity
        calc 10 * π * (|δ| * r) = 10 * π * |δ| * r := by ring
          _ ≤ 10 * π * |δ| * 1 := mul_le_mul_of_nonneg_left hr1.le h0
          _ = 10 * π * |δ| := mul_one _
      have hp := prop_9_3_2 (x := r * x) (by nlinarith) (δ * r) χ hχ hT0' hG
      rw [show δ * r / (r * x) = δ / x by field_simp] at hp
      have hE := err932N_le_ErN (q := q) hT0 hx0 hr hr1.le
      show ‖((eta2 r / r : ℝ) : ℂ) * (A r - M r)‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (eta2_div_nonneg r)]
      have hw0 := eta2_div_nonneg r
      have he0 := eta2_nonneg r
      calc eta2 r / r * ‖A r - M r‖ ≤ eta2 r / r * (err932N q T0 (δ * r) (r * x) * (r * x)) :=
            mul_le_mul_of_nonneg_left hp hw0
        _ = x * (eta2 r * err932N q T0 (δ * r) (r * x)) := by field_simp
        _ ≤ x * (eta2 r * ErN q T0 δ x r) := by gcongr
  have key : Schar χ (fun n => ((ArithmeticFunction.vonMangoldt n * etaU (n / x) : ℝ) : ℂ)) (δ / x) -
      (if q = 1 then 𝓕 (fun u => (etaU u : ℂ)) (-δ) * x else 0) = ∫ r, f r ∂μ := by
    rw [hSchar, hIG]; ring
  rw [key]
  calc ‖∫ r, f r ∂μ‖ ≤ ∫ r, ‖f r‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ r, x * (eta2 r * ErN q T0 δ x r) ∂μ :=
        integral_mono_of_nonneg (Eventually.of_forall fun r => norm_nonneg _) hB hpt
    _ = x * ∫ r, eta2 r * ErN q T0 δ x r ∂μ := MeasureTheory.integral_const_mul _ _
    _ ≤ x * err933N q T0 δ x := mul_le_mul_of_nonneg_left (integral_eta2_ErN_le hT50 δ hx0) hx0.le
    _ = err933N q T0 δ x * x := mul_comm _ _

end TernaryGoldbach.MajorArcs


