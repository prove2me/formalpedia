-- Prove2me | Definitions.hex_03.hex_d6.Def_Helfgott_EtaCore3
-- name    : Helfgott_EtaCore3
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-10T04:32:55.040434+00:00
-- url     : https://prove2.me/theorems/03d6c7af-d767-5b4d-a053-c7a5ddc99732
-- title:
--   Helfgott smoothing kernels core
-- statement:
--   Helfgott 的平滑核基础层：`mellinConv`、`hBase`、`h_H`、`η₊`、`η₂(t)=4max(log2−|log2t|,0)`、`φ(t)=t²e^{−t²/2}`、`η_*`（`etaStar`）、`κ` 等定义，以及 `Decay.lean` / `Eta2.lean` 中关于 η₂ 与 φ 的衰减、可积性与 Fourier 变换引理。

import Mathlib

open Real MeasureTheory Complex FourierTransform

namespace TernaryGoldbach

noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * t)

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e; simp [Complex.norm_exp]

end TernaryGoldbach

namespace TernaryGoldbach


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

/-- `φ(t) = t² e^{-t²/2}`. -/
noncomputable def phi (t : ℝ) : ℝ := t ^ 2 * Real.exp (-t ^ 2 / 2)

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


