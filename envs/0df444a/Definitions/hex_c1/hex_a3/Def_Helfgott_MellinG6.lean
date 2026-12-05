-- Prove2me | Definitions.hex_c1.hex_a3.Def_Helfgott_MellinG6
-- name    : Helfgott_MellinG6
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-05T13:40:32.026306+00:00
-- url     : https://prove2.me/theorems/c1a30605-46a0-5124-b096-83cc4705b875
-- title:
--   Mellin core MellinG6
-- statement:
--   External Lean formalization core, split part.
-- source:
--   calr3/ternary-goldbach, split for compile budget

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_09.hex_6f.Def_Helfgott_MellinF1
import Definitions.hex_d1.hex_23.Def_Helfgott_MellinF2
import Definitions.hex_81.hex_a5.Def_Helfgott_MellinF3
import Definitions.hex_3e.hex_7e.Def_Helfgott_MellinF4
import Definitions.hex_a7.hex_ed.Def_Helfgott_MellinG1
import Definitions.hex_c8.hex_24.Def_Helfgott_MellinG2
import Definitions.hex_cd.hex_06.Def_Helfgott_MellinG3
import Definitions.hex_73.hex_e0.Def_Helfgott_MellinG4
import Definitions.hex_66.hex_aa.Def_Helfgott_MellinG5

set_option maxHeartbeats 0

/- ===== TernaryGoldbach/Explicit/ZeroSumGen.lean ===== -/

/-!
# The sum over zeros, for an abstract datum and an abstract Mellin transform

`PolyDatum f B κ`: `f` entire, `|f(2 + iT)| ≥ 0.355`, `|f| ≤ B(T)` on `|w − (2 + iT)| ≤ 10`, `B ≥ 1`
monotone in `|T|` with `log B(T₀ + m) ≤ log B(T₀) + κm/T₀`. With a classification of the zeros in the
rectangle (`0` or `0 < ℜ < 1`), GRH up to `T₀`, and for `M` (the Mellin transform of the smoothing):
`|M(0)| ≤ G₀`, `M(1/2 + it) = F(t)` with `∫|F|² ≤ Q₁`, `∫|F'|² ≤ Q₂`, and a geometric tail bound above
`T₀`, the sum `Σ m_ρ M(ρ) x^ρ` is bounded as in `ZeroSumBound` (which is the case `L(s, χ)`, `G_δ`).
-/

open Complex MeasureTheory Set Filter Metric
open scoped Real

namespace TernaryGoldbach.Explicit

/-- A polynomial growth datum. -/
structure PolyDatum (f : ℂ → ℂ) (B : ℝ → ℝ) (κ : ℝ) : Prop where
  diff : Differentiable ℂ f
  center_ge : ∀ T : ℝ, 0.355 ≤ ‖f (2 + T * I)‖
  bound : ∀ T : ℝ, ∀ w ∈ closedBall (2 + T * I) 10, ‖f w‖ ≤ B T
  B_ge : ∀ T : ℝ, 1 ≤ B T
  B_mono : ∀ T T' : ℝ, |T| ≤ |T'| → B T ≤ B T'
  growth : ∀ T0 m : ℝ, 0 < T0 → 0 ≤ m → Real.log (B (T0 + m) / 0.355) ≤ Real.log (B T0 / 0.355) + κ * m / T0
  κ_nonneg : 0 ≤ κ

variable {f : ℂ → ℂ} {B : ℝ → ℝ} {κ : ℝ}

theorem PolyDatum.log_pos (hp : PolyDatum f B κ) (T : ℝ) : 0 < Real.log (B T / 0.355) := by
  apply Real.log_pos; rw [lt_div_iff₀ (by norm_num)]; linarith [hp.B_ge T]

theorem PolyDatum.log_mono (hp : PolyDatum f B κ) {T T' : ℝ} (h : |T| ≤ |T'|) :
    Real.log (B T / 0.355) ≤ Real.log (B T' / 0.355) :=
  Real.log_le_log (div_pos (by linarith [hp.B_ge T]) (by norm_num))
    (div_le_div_of_nonneg_right (hp.B_mono T T' h) (by norm_num))

/-- **Jensen** for a `PolyDatum`. -/
theorem zero_count_polyG (hp : PolyDatum f B κ) (T : ℝ) {r : ℝ} (hr : 0 < r) (hr10 : r < 10) :
    ((∑ᶠ u, MeromorphicOn.divisor f (closedBall (2 + T * I) |r|) u : ℤ) : ℝ) ≤
      Real.log (B T / 0.355) / Real.log (10 / r) := by
  have hc := hp.center_ge T
  have hc0 : f (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hB := hp.B_ge T
  have hf : AnalyticOnNhd ℂ f (closedBall (2 + T * I) |(10 : ℝ)|) := fun z _ => hp.diff.analyticAt z
  have h := hf.sum_divisor_le (r := r) (R := 10) (by rw [abs_of_pos hr]; exact hr)
    (by rw [abs_of_pos hr, abs_of_pos (by norm_num : (0:ℝ) < 10)]; exact hr10) (by linarith) hc0
    (fun w hw => hp.bound T w (sphere_subset_closedBall (by
      rwa [abs_of_pos (by norm_num : (0:ℝ) < 10)] at hw)))
  refine h.trans ?_
  have hBc : ‖f (2 + T * I)‖ ≤ B T := hp.bound T _ (mem_closedBall_self (by norm_num))
  have hpos : 0 < B T / ‖f (2 + T * I)‖ := div_pos (by linarith) (by linarith)
  have hle : Real.log (B T / ‖f (2 + T * I)‖) ≤ Real.log (B T / 0.355) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_left (by linarith) (by norm_num) hc)
  exact div_le_div_of_nonneg_right hle (Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith))

/-- **Window count** for the zeros of the rectangle. -/
theorem sum_multRectD_le (hp : PolyDatum f B κ) {T : ℝ} (S : Finset ℂ) (hS : S ⊆ zerosRectD f T)
    (c : ℝ) {r : ℝ} (hr : 0 < r) (hr10 : r < 10) (hball : ∀ u ∈ S, ‖u - (2 + c * I)‖ ≤ r) :
    ∑ u ∈ S, (multRectD f T u : ℝ) ≤ Real.log (B c / 0.355) / Real.log (10 / r) := by
  have h1 := sum_divB_le_finsum hp.diff (c := 2) (R := RT T) (c' := 2 + c * I) (r' := r) S fun u hu => by
    have hu' := hS hu
    rw [zerosRectD, Finset.mem_filter] at hu'
    obtain ⟨hu1, -⟩ := mem_zerosIn hu'.1
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have : 0 ≤ RT T / 2 := le_trans (norm_nonneg _) hu1.le
      linarith
    · rw [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hr]; exact hball u hu
  have h2 := zero_count_polyG hp c hr hr10
  unfold multRectD
  push_cast at h1 ⊢
  linarith

/-- Line windows (radius `2.3`), at `T₀`. -/
noncomputable def ZLg (B : ℝ → ℝ) (T0 : ℝ) : ℝ := Real.log (B (T0 + 3.48) / 0.355) / Real.log (10 / 2.3)
/-- Tail windows (radius `3`). -/
noncomputable def Z3g (B : ℝ → ℝ) (T0 : ℝ) : ℝ := Real.log (B T0 / 0.355) / Real.log (10 / 3)
noncomputable def c3g (κ T0 : ℝ) : ℝ := κ * 4.4 / T0 / Real.log (10 / 3)

theorem count_line_windowG (hp : PolyDatum f B κ) {T T0 : ℝ} (hT0 : 0 ≤ T0) (S : Finset ℂ)
    (hS : S ⊆ zerosRectD f T) (hre : ∀ u ∈ S, u.re = 1 / 2) (him : ∀ u ∈ S, |u.im| ≤ T0) (k : ℕ) :
    ∑ u ∈ S.filter (fun u => (⌊u.im / 3.48⌋ + Jl T0).toNat = k), (multRectD f T u : ℝ) ≤ ZLg B T0 := by
  set F := S.filter (fun u => (⌊u.im / 3.48⌋ + Jl T0).toNat = k) with hF
  rcases F.eq_empty_or_nonempty with hE | ⟨u0, hu0⟩
  · rw [hE, Finset.sum_empty]
    exact div_nonneg (hp.log_pos _).le (log_ratio_pos (by norm_num) (by norm_num)).le
  set c := ((k : ℝ) - Jl T0 + 1 / 2) * 3.48 with hc
  have hJ := lt_Jl hT0
  have hwin : ∀ u ∈ F, |u.im - c| ≤ 1.74 := by
    intro u hu
    obtain ⟨huS, hk⟩ := Finset.mem_filter.1 hu
    have hw := mem_line_window (h := 3.48) (by norm_num) hJ (him u huS)
    rw [hk] at hw
    rw [abs_le]; constructor <;> linarith [hw.1, hw.2]
  have hball : ∀ u ∈ F, ‖u - (2 + c * I)‖ ≤ 2.3 := by
    intro u hu
    have hr := hre u (Finset.mem_filter.1 hu).1
    refine norm_le_of_re_im (a := 1.5) (b := 1.74) (by norm_num) ?_ ?_ (by norm_num)
    · simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
      rw [hr]; norm_num
    · simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
      simpa using hwin u hu
  have h1 := sum_multRectD_le hp F ((Finset.filter_subset _ _).trans hS) c (r := 2.3)
    (by norm_num) (by norm_num) hball
  have hcT : |c| ≤ |T0 + 3.48| := by
    have h0 := hwin u0 hu0
    have h0' := him u0 (Finset.mem_filter.1 hu0).1
    rw [abs_of_pos (by linarith : (0:ℝ) < T0 + 3.48)]
    have := abs_sub_abs_le_abs_sub c u0.im
    rw [abs_sub_comm] at this
    linarith
  refine h1.trans ?_
  unfold ZLg
  exact div_le_div_of_nonneg_right (hp.log_mono hcT) (log_ratio_pos (by norm_num) (by norm_num)).le

theorem count_tail_windowG (hp : PolyDatum f B κ) {T T0 : ℝ} (hT0 : 0 < T0) (S : Finset ℂ)
    (hS : S ⊆ zerosRectD f T) (hre : ∀ u ∈ S, 0 < u.re ∧ u.re < 1) (him : ∀ u ∈ S, T0 < |u.im|)
    (k : ℕ) :
    ∑ u ∈ S.filter (fun u => ⌊(|u.im| - T0) / 4.4⌋₊ = k), (multRectD f T u : ℝ) ≤
      2 * Z3g B T0 + 2 * c3g κ T0 * (k + 1) := by
  set F := S.filter (fun u => ⌊(|u.im| - T0) / 4.4⌋₊ = k) with hF
  set c := T0 + ((k : ℝ) + 1 / 2) * 4.4 with hc
  have hL3 := log_ratio_pos (r := 3) (by norm_num) (by norm_num)
  have hpos : ∀ u ∈ F, (k : ℝ) * 4.4 ≤ |u.im| - T0 ∧ |u.im| - T0 < ((k : ℝ) + 1) * 4.4 := by
    intro u hu
    obtain ⟨huS, hk⟩ := Finset.mem_filter.1 hu
    have h0 : 0 ≤ (|u.im| - T0) / 4.4 := div_nonneg (by linarith [him u huS]) (by norm_num)
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((|u.im| - T0) / 4.4)
    rw [hk] at h1 h2
    constructor
    · rwa [le_div_iff₀ (by norm_num)] at h1
    · rwa [div_lt_iff₀ (by norm_num)] at h2
  have hcount : ∀ (F' : Finset ℂ), F' ⊆ F → ∀ c' : ℝ, |c'| = c →
      (∀ u ∈ F', ‖u - (2 + c' * I)‖ ≤ 3) →
        ∑ u ∈ F', (multRectD f T u : ℝ) ≤ Z3g B T0 + c3g κ T0 * (k + 1) := by
    intro F' hF' c' hc' hball
    have h1 := sum_multRectD_le hp F' ((hF'.trans (Finset.filter_subset _ _)).trans hS) c'
      (r := 3) (by norm_num) (by norm_num) hball
    have h2 : Real.log (B c' / 0.355) ≤ Real.log (B T0 / 0.355) + κ * (((k : ℝ) + 1 / 2) * 4.4) / T0 := by
      have e : Real.log (B c' / 0.355) ≤ Real.log (B (T0 + ((k : ℝ) + 1 / 2) * 4.4) / 0.355) := by
        apply hp.log_mono
        rw [hc', hc, abs_of_pos (by positivity : (0:ℝ) < T0 + ((k : ℝ) + 1 / 2) * 4.4)]
      exact e.trans (hp.growth T0 _ hT0 (by positivity))
    have h3 : κ * (((k : ℝ) + 1 / 2) * 4.4) / T0 ≤ κ * 4.4 / T0 * (k + 1) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hT0]
      have := hp.κ_nonneg
      nlinarith
    refine h1.trans ?_
    unfold Z3g c3g
    rw [div_add' _ _ _ hL3.ne', div_le_div_iff_of_pos_right hL3]
    rw [show κ * 4.4 / T0 / Real.log (10 / 3) * ((k : ℝ) + 1) * Real.log (10 / 3) =
      κ * 4.4 / T0 * (k + 1) by field_simp]
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not F (fun u => 0 < u.im)]
  have hp' := hcount (F.filter fun u => 0 < u.im) (Finset.filter_subset _ _) c
    (abs_of_pos (by positivity)) (fun u hu => by
      obtain ⟨huF, him0⟩ := Finset.mem_filter.1 hu
      obtain ⟨hp1, hp2⟩ := hpos u huF
      obtain ⟨hr1, hr2⟩ := hre u (Finset.mem_filter.1 huF).1
      rw [abs_of_pos him0] at hp1 hp2
      refine norm_le_of_re_im (a := 2) (b := 2.2) (by norm_num) ?_ ?_ (by norm_num)
      · simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
        rw [abs_le]; constructor <;> linarith
      · simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
        rw [abs_le]; constructor <;> linarith)
  have hn := hcount (F.filter fun u => ¬ 0 < u.im) (Finset.filter_subset _ _) (-c)
    (by rw [abs_neg, abs_of_pos (by positivity)]) (fun u hu => by
      obtain ⟨huF, him0⟩ := Finset.mem_filter.1 hu
      obtain ⟨hp1, hp2⟩ := hpos u huF
      obtain ⟨hr1, hr2⟩ := hre u (Finset.mem_filter.1 huF).1
      push Not at him0
      rw [abs_of_nonpos him0] at hp1 hp2
      refine norm_le_of_re_im (a := 2) (b := 2.2) (by norm_num) ?_ ?_ (by norm_num)
      · simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero]
        rw [abs_le]; constructor <;> linarith
      · simp only [Complex.sub_im, Complex.add_im, Complex.im_ofNat, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, zero_add]
        rw [abs_le]; constructor <;> linarith)
  linarith

/-- `E₁` for general Plancherel bounds `Q₁ ≥ ∫|F|²`, `Q₂ ≥ ∫|F'|²`. -/
noncomputable def E1g (B : ℝ → ℝ) (T0 Q1 Q2 : ℝ) : ℝ :=
  ZLg B T0 * ((1 / 3.48) * √(Q1 * (2 * (Jl T0 * 3.48))) + √(Q2 * (2 * (Jl T0 * 3.48))))

/-- `E₂` for a geometric tail `E_B ρ_B^k + E_A ρ_A^k`. -/
noncomputable def E2g (B : ℝ → ℝ) (κ T0 EB' EA' ρB ρA : ℝ) : ℝ :=
  EB' * (2 * Z3g B T0 / (1 - ρB) + 2 * c3g κ T0 / (1 - ρB) ^ 2) +
    EA' * (2 * Z3g B T0 / (1 - ρA) + 2 * c3g κ T0 / (1 - ρA) ^ 2)

/-- **The sum over zeros** (generic). -/
theorem zero_sum_boundG (hp : PolyDatum f B κ)
    (hcls : ∀ T : ℝ, ∀ u ∈ zerosRectD f T, f u = 0 ∧ (u = 0 ∨ (0 < u.re ∧ u.re < 1)))
    {T0 : ℝ} (hT0 : 50 ≤ T0)
    (hG : ∀ ρ : ℂ, f ρ = 0 → 0 < ρ.re → ρ.re < 1 → |ρ.im| ≤ T0 → ρ.re = 1 / 2)
    (M : ℂ → ℂ) {G0 : ℝ} (hM0 : ‖M 0‖ ≤ G0)
    {F F' : ℝ → ℂ} (hMF : ∀ t : ℝ, M (((1 / 2 : ℝ) : ℂ) + t * I) = F t)
    (hF : ∀ t, HasDerivAt F (F' t) t) (hF' : Continuous F')
    {Q1 Q2 : ℝ} (hQ1 : 0 < Q1) (hQ2 : 0 < Q2)
    (hF2 : Integrable fun t => ‖F t‖ ^ 2) (hF2' : Integrable fun t => ‖F' t‖ ^ 2)
    (hFQ : ∫ t, ‖F t‖ ^ 2 ≤ Q1) (hFQ' : ∫ t, ‖F' t‖ ^ 2 ≤ Q2)
    {EB' EA' ρB ρA : ℝ} (hEB : 0 ≤ EB') (hEA : 0 ≤ EA') (hρB0 : 0 ≤ ρB) (hρB1 : ρB < 1)
    (hρA0 : 0 ≤ ρA) (hρA1 : ρA < 1)
    (htail : ∀ s : ℂ, 0 < s.re → s.re < 1 → T0 < |s.im| →
      ‖M s‖ ≤ EB' * ρB ^ ⌊(|s.im| - T0) / 4.4⌋₊ + EA' * ρA ^ ⌊(|s.im| - T0) / 4.4⌋₊)
    {x : ℝ} (hx : 1 ≤ x) (T : ℝ) :
    ‖∑ u ∈ zerosRectD f T, (multRectD f T u : ℂ) * (M u * (x : ℂ) ^ u)‖ ≤
      G0 * Z3g B 0 + √x * E1g B T0 Q1 Q2 + x * E2g B κ T0 EB' EA' ρB ρA := by
  set Z := zerosRectD f T with hZ
  set m : ℂ → ℝ := fun u => (multRectD f T u : ℝ) with hmdef
  have hm : ∀ u, 0 ≤ m u := fun u => Nat.cast_nonneg _
  have hx0 : 0 < x := by linarith
  have hT00 : 0 < T0 := by linarith
  have h1 : ‖∑ u ∈ Z, (multRectD f T u : ℂ) * (M u * (x : ℂ) ^ u)‖ ≤
      ∑ u ∈ Z, m u * (‖M u‖ * x ^ u.re) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_cpow_x hx0]
  refine h1.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not Z (fun u => u = 0),
    ← Finset.sum_filter_add_sum_filter_not (Z.filter fun u => ¬ u = 0) (fun u => |u.im| ≤ T0)]
  have hcases : ∀ u ∈ Z.filter (fun u => ¬ u = 0), f u = 0 ∧ 0 < u.re ∧ u.re < 1 := by
    intro u hu
    obtain ⟨huZ, hu0⟩ := Finset.mem_filter.1 hu
    obtain ⟨hL, hc⟩ := hcls T u huZ
    rcases hc with h | h
    · exact absurd h hu0
    · exact ⟨hL, h⟩
  have hG00 : 0 ≤ G0 := (norm_nonneg _).trans hM0
  -- the zero at `0`
  have hA : ∑ u ∈ Z.filter (fun u => u = 0), m u * (‖M u‖ * x ^ u.re) ≤ G0 * Z3g B 0 := by
    have hcount := sum_multRectD_le hp (Z.filter fun u => u = 0) (Finset.filter_subset _ _) 0
      (r := 3) (by norm_num) (by norm_num) (fun u hu => by
        rw [(Finset.mem_filter.1 hu).2]; norm_num)
    have hpt : ∀ u ∈ Z.filter (fun u => u = 0), m u * (‖M u‖ * x ^ u.re) ≤ m u * G0 := by
      intro u hu
      rw [(Finset.mem_filter.1 hu).2, Complex.zero_re, Real.rpow_zero, mul_one]
      exact mul_le_mul_of_nonneg_left hM0 (hm 0)
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.sum_mul, mul_comm]
    have : ∑ u ∈ Z.filter (fun u => u = 0), m u ≤ Z3g B 0 := by
      unfold Z3g; simpa using hcount
    exact mul_le_mul_of_nonneg_left this hG00
  -- zeros on the critical line, `|γ| ≤ T₀`
  have hB : ∑ u ∈ (Z.filter fun u => ¬ u = 0).filter (fun u => |u.im| ≤ T0),
      m u * (‖M u‖ * x ^ u.re) ≤ √x * E1g B T0 Q1 Q2 := by
    set S := (Z.filter fun u => ¬ u = 0).filter (fun u => |u.im| ≤ T0) with hS
    have hSZ : S ⊆ Z := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hre : ∀ u ∈ S, u.re = 1 / 2 := by
      intro u hu
      obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
      obtain ⟨hL, hr1, hr2⟩ := hcases u hu1
      exact hG u hL hr1 hr2 hu2
    have him : ∀ u ∈ S, |u.im| ≤ T0 := fun u hu => (Finset.mem_filter.1 hu).2
    have heq : ∀ u ∈ S, m u * (‖M u‖ * x ^ u.re) = √x * (m u * ‖F u.im‖) := by
      intro u hu
      have hu' : u = ((1 / 2 : ℝ) : ℂ) + (u.im : ℂ) * I := by
        apply Complex.ext <;> simp [hre u hu]
      rw [hre u hu, ← Real.sqrt_eq_rpow, ← hMF u.im, ← hu']; ring
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hJ := lt_Jl hT00.le
    have hJh : 0 < (Jl T0 : ℝ) * 3.48 := by linarith
    have hZL0 : 0 ≤ ZLg B T0 :=
      div_nonneg (hp.log_pos _).le (log_ratio_pos (by norm_num) (by norm_num)).le
    refine (sum_window_le m (fun u _ => hm u) (h := 3.48) (by norm_num) (Jl T0) hJ him hZL0
      (fun k => count_line_windowG hp hT00.le S hSZ hre him k) hF hF').trans ?_
    unfold E1g
    refine mul_le_mul_of_nonneg_left ?_ hZL0
    have hFc : Continuous F := continuous_iff_continuousAt.2 fun t => (hF t).continuousAt
    have e : (Jl T0 : ℝ) * 3.48 - -(Jl T0 * 3.48) = 2 * (Jl T0 * 3.48) := by ring
    have i1 := intervalIntegral_norm_le_sqrt hFc hF2 hQ1 hFQ (a := -(Jl T0 * 3.48))
      (b := Jl T0 * 3.48) (by linarith)
    have i2 := intervalIntegral_norm_le_sqrt hF' hF2' hQ2 hFQ' (a := -(Jl T0 * 3.48))
      (b := Jl T0 * 3.48) (by linarith)
    rw [e] at i1 i2
    have := mul_le_mul_of_nonneg_left i1 (by positivity : (0:ℝ) ≤ 1 / 3.48)
    linarith
  -- zeros above `T₀`
  have hC : ∑ u ∈ (Z.filter fun u => ¬ u = 0).filter (fun u => ¬ |u.im| ≤ T0),
      m u * (‖M u‖ * x ^ u.re) ≤ x * E2g B κ T0 EB' EA' ρB ρA := by
    set S := (Z.filter fun u => ¬ u = 0).filter (fun u => ¬ |u.im| ≤ T0) with hS
    have hSZ : S ⊆ Z := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hre : ∀ u ∈ S, 0 < u.re ∧ u.re < 1 := fun u hu => (hcases u (Finset.mem_filter.1 hu).1).2
    have him : ∀ u ∈ S, T0 < |u.im| := fun u hu => not_le.1 (Finset.mem_filter.1 hu).2
    set idx : ℂ → ℕ := fun u => ⌊(|u.im| - T0) / 4.4⌋₊ with hidx
    have hpt : ∀ u ∈ S, m u * (‖M u‖ * x ^ u.re) ≤
        x * (m u * (EB' * ρB ^ idx u) + m u * (EA' * ρA ^ idx u)) := by
      intro u hu
      obtain ⟨hr1, hr2⟩ := hre u hu
      have hGb := htail u hr1 hr2 (him u hu)
      have hxr : x ^ u.re ≤ x := by
        calc x ^ u.re ≤ x ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx hr2.le
          _ = x := Real.rpow_one x
      have hGn := norm_nonneg (M u)
      calc m u * (‖M u‖ * x ^ u.re) ≤ m u * ((EB' * ρB ^ idx u + EA' * ρA ^ idx u) * x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hGb hxr (Real.rpow_nonneg hx0.le _) (hGn.trans hGb)) (hm u)
        _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hx0.le
    rw [Finset.sum_add_distrib]
    have hZw : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => idx u = k), m u ≤ 2 * Z3g B T0 + 2 * c3g κ T0 * (k + 1) :=
      fun k => count_tail_windowG hp hT00 S hSZ hre him k
    have hZ3 : 0 ≤ Z3g B T0 :=
      div_nonneg (hp.log_pos _).le (log_ratio_pos (by norm_num) (by norm_num)).le
    have hc3 : 0 ≤ c3g κ T0 :=
      div_nonneg (div_nonneg (mul_nonneg hp.κ_nonneg (by norm_num)) hT00.le)
        (log_ratio_pos (by norm_num) (by norm_num)).le
    have g1 := sum_geom_windows m (fun u _ => hm u) idx (Z0 := 2 * Z3g B T0) (c := 2 * c3g κ T0)
      (E := EB') (ρ := ρB) (by linarith) (by linarith) hEB hρB0 hρB1 (fun k => by
        have := hZw k; linarith)
    have g2 := sum_geom_windows m (fun u _ => hm u) idx (Z0 := 2 * Z3g B T0) (c := 2 * c3g κ T0)
      (E := EA') (ρ := ρA) (by linarith) (by linarith) hEA hρA0 hρA1 (fun k => by
        have := hZw k; linarith)
    unfold E2g
    linarith
  linarith

end TernaryGoldbach.Explicit


/- ===== TernaryGoldbach/Explicit/ZetaPoly.lean ===== -/

/-!
# Polynomial growth of `(s − 1)ζ(s)`, and its zeros in the rectangle

With the rotation bound for `Γ(1 − w)` (angle `π/2 − 1/(|t|+1)`, as in `LGrowthPoly`) the factor
`e^{π|t|/2}` from `sin(πw/2)` cancels: `|zetaF| ≤ B'_ζ(T) = 5.61·10⁵ (|T|+22)³ (1.25(|T|+11))⁹` on
`|w − (2 + iT)| ≤ 10`. The zeros of `zetaF` in the rectangle `(−1/2, 3/2) × (−T, T)` lie in `0 < ℜs < 1`.
-/

open Complex MeasureTheory Set Filter Metric
open scoped Real Topology

namespace TernaryGoldbach.Explicit

/-- **Polynomial growth on the left**: for `−8 ≤ ℜw ≤ 1/4`,
`|zetaF(w)| ≤ 2·40320·1.18·(π/2)·e · (1.25(|ℑw|+1))⁹ |w − 1| (|1 − w| + |1 − w||w|/(1 − ℜw))`. -/
theorem norm_zetaF_left_poly {w : ℂ} (h1 : -8 ≤ w.re) (h2 : w.re ≤ 1 / 4) :
    ‖zetaF w‖ ≤ 2 * 40320 * 1.18 * (π / 2) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) *
      ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by
  have hpi := Real.pi_gt_three
  have hR0 : 0 < 1 - w.re := by linarith
  have hP1 : (1:ℝ) ≤ (1.25 * (|w.im| + 1)) ^ (9 : ℝ) :=
    Real.one_le_rpow (by nlinarith [abs_nonneg w.im]) (by norm_num)
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : zetaF 0 = 1 / 2 := by
      rw [zetaF_of_ne (by norm_num), riemannZeta_zero]; norm_num
    rw [h0]
    simp only [zero_sub, norm_neg, norm_one, Complex.zero_im, abs_zero, sub_zero, norm_zero,
      Complex.zero_re, mul_zero, zero_div, add_zero, mul_one, zero_add]
    norm_num
    have he := Real.exp_one_gt_d9
    nlinarith
  rw [zetaF_left_eq hw0 h2]
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨hφ0, hφ, -, hφt⟩ := angle_facts w.im
  set φ := π / 2 - 1 / (|w.im| + 1) with hφdef
  have hcp : ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ ≤ 1 := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    simp; linarith
  have hre1 : (1 - w).re = 1 - w.re := by simp
  have him1 : |(1 - w).im| = |w.im| := by simp
  have hG : ‖Complex.Gamma (1 - w)‖ ≤ Real.exp (-(φ * |w.im|)) * 40320 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) := by
    have h := norm_Gamma_le_rot (a := 1 - w) (by rw [hre1]; linarith) hφ0 hφ
    rw [hre1, him1] at h
    refine h.trans ?_
    have hΓ := Gamma_le_40320 (x := 1 - w.re) (by linarith) (by linarith)
    have hc := cos_rpow_neg_le w.im (a := 1 - w.re) (by linarith)
    have hc' : (1.25 * (|w.im| + 1)) ^ (1 - w.re) ≤ (1.25 * (|w.im| + 1)) ^ (9 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg w.im]) (by linarith)
    have hcp0 : 0 ≤ (Real.cos φ) ^ (-(1 - w.re)) :=
      Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by positivity) (angle_facts w.im).2.2.1)) _
    have he := Real.exp_pos (-(φ * |w.im|))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ he.le) (hc.trans hc') hcp0 (by positivity)
  have hsin : ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := by
    refine (norm_sin_le_mul _).trans (le_of_eq ?_)
    have hn : ‖(π : ℂ) * w / 2‖ = π / 2 * ‖w‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num; ring
    have him : ((π : ℂ) * w / 2).im = π * w.im / 2 := by simp
    rw [hn, him, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  have hZ : ‖zetaF (1 - w)‖ ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by
    have := norm_zetaF_le (s := 1 - w) (by rw [hre1]; linarith)
    rwa [hre1, show (1 - w - 1) = -w by ring, norm_neg] at this
  have hexp : Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2) ≤ Real.exp 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (π / 2 - φ) * |w.im| ≤ 1 := hφt
    nlinarith
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
  have hZ0 : 0 ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by positivity
  have hP0 : 0 ≤ (1.25 * (|w.im| + 1)) ^ (9 : ℝ) := by positivity
  have hsw : ‖Complex.sin (π * w / 2)‖ / ‖w‖ ≤ 1.18 * (π / 2) * Real.exp (π * |w.im| / 2) := by
    rw [div_le_iff₀ hwn]
    calc ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := hsin
      _ = _ := by ring
  calc ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
        ‖Complex.sin (π * w / 2)‖ * (‖zetaF (1 - w)‖ / ‖w‖))
      = ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
          (‖Complex.sin (π * w / 2)‖ / ‖w‖) * ‖zetaF (1 - w)‖) := by ring
    _ ≤ ‖w - 1‖ * (2 * 1 * (Real.exp (-(φ * |w.im|)) * 40320 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ)) *
          (1.18 * (π / 2) * Real.exp (π * |w.im| / 2)) *
          (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))) := by gcongr
    _ = 2 * 40320 * 1.18 * (π / 2) * (Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2)) *
          (1.25 * (|w.im| + 1)) ^ (9 : ℝ) * ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by ring
    _ ≤ 2 * 40320 * 1.18 * (π / 2) * Real.exp 1 *
          (1.25 * (|w.im| + 1)) ^ (9 : ℝ) * ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by
        gcongr

/-- `B'_ζ(T) = 5.61·10⁵ (|T|+22)³ (1.25(|T|+11))⁹`. -/
noncomputable def BPz (T : ℝ) : ℝ := 5.61e5 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ (9 : ℝ)

theorem BPz_ge (T : ℝ) : 5.61e5 * (|T| + 22) ^ 3 ≤ BPz T := by
  unfold BPz
  have : (1:ℝ) ≤ (1.25 * (|T| + 11)) ^ (9 : ℝ) := Real.one_le_rpow (by nlinarith [abs_nonneg T]) (by norm_num)
  have h0 : 0 ≤ 5.61e5 * (|T| + 22) ^ 3 := by positivity
  nlinarith

theorem norm_zetaF_le_BPz (T : ℝ) {w : ℂ} (hw : w ∈ closedBall (2 + T * I) 10) :
    ‖zetaF w‖ ≤ BPz T := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm (w - (2 + T * I))
  have him := Complex.abs_im_le_norm (w - (2 + T * I))
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im,
    Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, add_zero] at hre him
  have hwim1 : |w.im| ≤ |T| + 10 := by
    have := abs_sub_abs_le_abs_sub w.im T; linarith [abs_sub_comm w.im T]
  have hre1 : -8 ≤ w.re := by linarith [neg_abs_le (w.re - 2)]
  have hre2 : w.re ≤ 12 := by linarith [le_abs_self (w.re - 2)]
  have hT0 := abs_nonneg T
  have hwn : ‖w‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    have : |w.re| ≤ 12 := abs_le.2 ⟨by linarith, hre2⟩
    linarith
  have hw1 : ‖w - 1‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have : |(w - 1).re| ≤ 11 := by simp; rw [abs_le]; constructor <;> linarith
    have h2 : |(w - 1).im| = |w.im| := by simp
    linarith
  have h1w : ‖1 - w‖ ≤ |T| + 22 := by rw [norm_sub_rev]; exact hw1
  have hB := BPz_ge T
  rcases le_total w.re (1 / 4) with h | h
  · refine (norm_zetaF_left_poly hre1 h).trans ?_
    have hR : 3 / 4 ≤ 1 - w.re := by linarith
    have hX : ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ 1.38 * (|T| + 22) ^ 2 := by
      have h3 : ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ (|T| + 22) * (|T| + 22) / (3 / 4) := by
        apply div_le_div₀ (by positivity) (mul_le_mul h1w hwn (norm_nonneg _) (by positivity))
          (by norm_num) hR
      nlinarith
    have hP : (1.25 * (|w.im| + 1)) ^ (9 : ℝ) ≤ (1.25 * (|T| + 11)) ^ (9 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hpi := Real.pi_lt_d4
    have he := Real.exp_one_lt_d9
    calc 2 * 40320 * 1.18 * (π / 2) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) *
          ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))
        ≤ 2 * 40320 * 1.18 * (3.1416 / 2) * 2.7182818286 * (1.25 * (|T| + 11)) ^ (9 : ℝ) *
          (|T| + 22) * (1.38 * (|T| + 22) ^ 2) := by gcongr
      _ ≤ BPz T := by
          unfold BPz
          have hx : 0 ≤ (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ (9 : ℝ) := by positivity
          have : (2 * 40320 * 1.18 * (3.1416 / 2) * 2.7182818286 * 1.38 : ℝ) ≤ 5.61e5 := by norm_num
          calc 2 * 40320 * 1.18 * (3.1416 / 2) * 2.7182818286 * (1.25 * (|T| + 11)) ^ (9 : ℝ) *
                (|T| + 22) * (1.38 * (|T| + 22) ^ 2)
              = (2 * 40320 * 1.18 * (3.1416 / 2) * 2.7182818286 * 1.38) *
                ((|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ (9 : ℝ)) := by ring
            _ ≤ 5.61e5 * ((|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ (9 : ℝ)) :=
                mul_le_mul_of_nonneg_right this hx
            _ = _ := by ring
  · refine (norm_zetaF_le (by linarith)).trans ?_
    have h3 : ‖w‖ * ‖w - 1‖ / w.re ≤ (|T| + 22) * (|T| + 22) / (1 / 4) :=
      div_le_div₀ (by positivity) (mul_le_mul hwn hw1 (norm_nonneg _) (by positivity)) (by norm_num) h
    have : ‖w‖ + ‖w‖ * ‖w - 1‖ / w.re ≤ 5 * (|T| + 22) ^ 2 := by nlinarith
    refine this.trans ?_
    have : 5 * (|T| + 22) ^ 2 ≤ 5.61e5 * (|T| + 22) ^ 3 := by
      have h22 : (22:ℝ) ≤ |T| + 22 := by linarith
      nlinarith [sq_nonneg (|T| + 22)]
    linarith

theorem polyDatum_zeta : PolyDatum zetaF BPz 12 where
  diff := differentiable_zetaF
  center_ge := zetaF_center_ge
  bound := fun T w hw => norm_zetaF_le_BPz T hw
  B_ge := fun T => by
    have := BPz_ge T
    have : (1:ℝ) ≤ 5.61e5 * (|T| + 22) ^ 3 := by
      have : (22:ℝ) ^ 3 ≤ (|T| + 22) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith [abs_nonneg T]) 3
      nlinarith
    linarith
  B_mono := fun T T' h => by
    unfold BPz
    have h1 : (|T| + 22) ^ 3 ≤ (|T'| + 22) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h2 : (1.25 * (|T| + 11)) ^ (9 : ℝ) ≤ (1.25 * (|T'| + 11)) ^ (9 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 (by positivity) (by positivity)
  growth := fun T0 m hT0 hm => by
    have e : ∀ c : ℝ, 0 ≤ c → Real.log (BPz c / 0.355) = Real.log 5.61e5 + 3 * Real.log (c + 22) +
        9 * Real.log (1.25 * (c + 11)) - Real.log 0.355 := by
      intro c hc
      unfold BPz
      rw [abs_of_nonneg hc, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity)
        (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_rpow (by positivity)]
      push_cast; ring
    rw [e _ (by linarith), e _ hT0.le]
    have h1 : Real.log (T0 + m + 22) - Real.log (T0 + 22) ≤ m / T0 := by
      rw [← Real.log_div (by linarith) (by linarith)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one (by linarith), div_le_div_iff₀ (by linarith) hT0]; nlinarith
    have h2 : Real.log (1.25 * (T0 + m + 11)) - Real.log (1.25 * (T0 + 11)) ≤ m / T0 := by
      rw [← Real.log_div (by positivity) (by positivity)]
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) hT0]; nlinarith
    have : 12 * m / T0 = 3 * (m / T0) + 9 * (m / T0) := by ring
    linarith
  κ_nonneg := by norm_num

/-! ## Zeros of `zetaF` in the rectangle -/

theorem zetaF_ne_zero_re_zero {s : ℂ} (h0 : s.re = 0) : zetaF s ≠ 0 := by
  by_cases hs0 : s = 0
  · subst hs0; rw [zetaF_of_ne (by norm_num), riemannZeta_zero]; norm_num
  rw [zetaF_left_eq hs0 (by rw [h0]; norm_num)]
  have hs1 : s ≠ 1 := by intro h; rw [h] at h0; simp at h0
  have hre1 : (1 - s).re = 1 := by simp [h0]
  have h1s : 1 - s ≠ 1 := by intro h; apply hs0; linear_combination -h
  refine mul_ne_zero (sub_ne_zero.2 hs1) (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    two_ne_zero ?_) ?_) ?_) (div_ne_zero ?_ (neg_ne_zero.2 hs0)))
  · rw [Complex.cpow_ne_zero_iff]; left
    exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  · apply Complex.Gamma_ne_zero
    intro m hm
    have := congrArg Complex.re hm
    rw [hre1] at this; simp at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  · rw [Ne, Complex.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    apply hs0
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hs : s = 2 * (k : ℂ) := by
      have : (π : ℂ) * (s - 2 * k) = 0 := by linear_combination 2 * hk
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hπ
      · linear_combination h
    have hk0 : k = 0 := by
      have := congrArg Complex.re hs
      simp [h0] at this
      exact_mod_cast this
    rw [hs, hk0]; simp
  · rw [zetaF_of_ne h1s]
    refine mul_ne_zero (by rw [show 1 - s - 1 = -s by ring]; exact neg_ne_zero.2 hs0) ?_
    exact riemannZeta_ne_zero_of_one_le_re (by rw [hre1])

theorem zetaF_ne_zero_one_le {s : ℂ} (h : 1 ≤ s.re) : zetaF s ≠ 0 := by
  by_cases hs1 : s = 1
  · subst hs1; rw [zetaF_one]; exact one_ne_zero
  rw [zetaF_of_ne hs1]
  exact mul_ne_zero (sub_ne_zero.2 hs1) (riemannZeta_ne_zero_of_one_le_re h)

/-- The zeros of `zetaF` in the rectangle lie in `0 < ℜs < 1`. -/
theorem zerosRectD_zetaF_cases {T : ℝ} {u : ℂ} (hu : u ∈ zerosRectD zetaF T) :
    zetaF u = 0 ∧ (u = 0 ∨ (0 < u.re ∧ u.re < 1)) := by
  rw [zerosRectD, Finset.mem_filter] at hu
  obtain ⟨hu, h1, h2, -, -⟩ := hu
  simp only [zT_re, wT_re] at h1 h2
  have hL := eq_zero_of_mem_zerosIn differentiable_zetaF hu
  refine ⟨hL, Or.inr ⟨?_, ?_⟩⟩
  · by_contra h
    push Not at h
    rcases lt_or_eq_of_le h with h' | h'
    · exact zetaF_ne_zero_strip (by linarith) h' hL
    · exact zetaF_ne_zero_re_zero h' hL
  · by_contra h
    push Not at h
    exact zetaF_ne_zero_one_le h hL

/-! ## A sharper polynomial bound: `|ζ(1 − w)| ≤ ζ(2)` for `ℜw ≤ −1` -/

theorem norm_zeta_le_of_two_le {s : ℂ} (hs : 2 ≤ s.re) : ‖riemannZeta s‖ ≤ π ^ 2 / 6 := by
  rw [← LSeries_one_eq_riemannZeta (by linarith), LSeries]
  refine tsum_of_norm_bounded hasSum_zeta_two fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · simp [h0]
  · have hn : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    simp only [Pi.one_apply, norm_one]
    rw [← Real.rpow_two]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hn hs)

theorem Gamma_le_four_thirds {x : ℝ} (h1 : 3 / 4 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 4 / 3 := by
  have h34 : Real.Gamma (3 / 4) ≤ 4 / 3 := by
    have e := Real.Gamma_add_one (s := 3 / 4) (by norm_num)
    have h := Gamma_le_one_of_mem (x := 3 / 4 + 1) (by norm_num) (by norm_num)
    rw [e] at h
    nlinarith
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 3 / 4) (y := 2) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [Real.Gamma_two] at h
  exact h.trans (max_le h34 (by norm_num))

/-- Far left (`−8 ≤ ℜw ≤ −1`): `|zetaF(w)| ≤ 3360 e (1.25(|ℑw|+1))⁹ |w − 1|`. -/
theorem norm_zetaF_far {w : ℂ} (h1 : -8 ≤ w.re) (h2 : w.re ≤ -1) :
    ‖zetaF w‖ ≤ 3360 * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) * ‖w - 1‖ := by
  have hpi := Real.pi_gt_three
  have hw1 : w ≠ 1 := by intro h; rw [h] at h2; simp at h2; linarith
  have h1w : 1 - w ≠ 1 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hFE := riemannZeta_one_sub (s := 1 - w) (fun n h => by
    have := congrArg Complex.re h; simp at this; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith) h1w
  rw [show 1 - (1 - w) = w by ring] at hFE
  rw [zetaF_of_ne hw1, hFE]
  obtain ⟨hφ0, hφ, -, hφt⟩ := angle_facts w.im
  set φ := π / 2 - 1 / (|w.im| + 1) with hφdef
  have hre1 : (1 - w).re = 1 - w.re := by simp
  have him1 : |(1 - w).im| = |w.im| := by simp
  have hcp : ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ ≤ (2 * π) ^ (-2 : ℝ) := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    simp; linarith
  have hG : ‖Complex.Gamma (1 - w)‖ ≤ Real.exp (-(φ * |w.im|)) * 40320 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) := by
    have h := norm_Gamma_le_rot (a := 1 - w) (by rw [hre1]; linarith) hφ0 hφ
    rw [hre1, him1] at h
    refine h.trans ?_
    have hΓ := Gamma_le_40320 (x := 1 - w.re) (by linarith) (by linarith)
    have hc := cos_rpow_neg_le w.im (a := 1 - w.re) (by linarith)
    have hc' : (1.25 * (|w.im| + 1)) ^ (1 - w.re) ≤ (1.25 * (|w.im| + 1)) ^ (9 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg w.im]) (by linarith)
    have hcp0 : 0 ≤ (Real.cos φ) ^ (-(1 - w.re)) :=
      Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by positivity) (angle_facts w.im).2.2.1)) _
    have he := Real.exp_pos (-(φ * |w.im|))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ he.le) (hc.trans hc') hcp0 (by positivity)
  have hcos : ‖Complex.cos (π * (1 - w) / 2)‖ ≤ Real.exp (π * |w.im| / 2) := by
    rw [show (π : ℂ) * (1 - w) / 2 = π / 2 - π * w / 2 by ring, Complex.cos_pi_div_two_sub]
    refine (norm_sin_le_exp _).trans (le_of_eq ?_)
    congr 1
    have him : ((π : ℂ) * w / 2).im = π * w.im / 2 := by simp
    rw [him, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  have hZ : ‖riemannZeta (1 - w)‖ ≤ π ^ 2 / 6 := norm_zeta_le_of_two_le (by rw [hre1]; linarith)
  have hexp : Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2) ≤ Real.exp 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (π / 2 - φ) * |w.im| ≤ 1 := hφt
    nlinarith
  have hpp : (2 * π) ^ (-2 : ℝ) * (π ^ 2 / 6) = 1 / 24 := by
    rw [Real.rpow_neg (by positivity), show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    field_simp; ring
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  have hP0 : 0 ≤ (1.25 * (|w.im| + 1)) ^ (9 : ℝ) := by positivity
  calc ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
        ‖Complex.cos (π * (1 - w) / 2)‖ * ‖riemannZeta (1 - w)‖)
      ≤ ‖w - 1‖ * (2 * (2 * π) ^ (-2 : ℝ) * (Real.exp (-(φ * |w.im|)) * 40320 *
          (1.25 * (|w.im| + 1)) ^ (9 : ℝ)) * Real.exp (π * |w.im| / 2) * (π ^ 2 / 6)) := by
        gcongr
    _ = 2 * 40320 * ((2 * π) ^ (-2 : ℝ) * (π ^ 2 / 6)) *
          (Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2)) *
          (1.25 * (|w.im| + 1)) ^ (9 : ℝ) * ‖w - 1‖ := by ring
    _ ≤ 2 * 40320 * (1 / 24) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ (9 : ℝ) * ‖w - 1‖ := by
        rw [hpp]; gcongr
    _ = _ := by ring

/-- Near left (`−1 ≤ ℜw ≤ 1/4`): `|zetaF(w)| ≤ 2·(4/3)·e·1.18·(π/2)·(1.25(|ℑw|+1))²|w − 1|·(…)`. -/
theorem norm_zetaF_near {w : ℂ} (h1 : -1 ≤ w.re) (h2 : w.re ≤ 1 / 4) :
    ‖zetaF w‖ ≤ 2 * (4 / 3) * 1.18 * (π / 2) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ (2 : ℝ) *
      ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by
  have hpi := Real.pi_gt_three
  have hR0 : 0 < 1 - w.re := by linarith
  have hP1 : (1:ℝ) ≤ (1.25 * (|w.im| + 1)) ^ (2 : ℝ) :=
    Real.one_le_rpow (by nlinarith [abs_nonneg w.im]) (by norm_num)
  by_cases hw0 : w = 0
  · subst hw0
    have h0 : zetaF 0 = 1 / 2 := by
      rw [zetaF_of_ne (by norm_num), riemannZeta_zero]; norm_num
    rw [h0]
    simp only [zero_sub, norm_neg, norm_one, Complex.zero_im, abs_zero, sub_zero, norm_zero,
      Complex.zero_re, mul_zero, zero_div, add_zero, mul_one, zero_add]
    norm_num
    have he := Real.exp_one_gt_d9
    nlinarith
  rw [zetaF_left_eq hw0 h2]
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  obtain ⟨hφ0, hφ, -, hφt⟩ := angle_facts w.im
  set φ := π / 2 - 1 / (|w.im| + 1) with hφdef
  have hcp : ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ ≤ 1 := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    simp; linarith
  have hre1 : (1 - w).re = 1 - w.re := by simp
  have him1 : |(1 - w).im| = |w.im| := by simp
  have hG : ‖Complex.Gamma (1 - w)‖ ≤ Real.exp (-(φ * |w.im|)) * (4 / 3) * (1.25 * (|w.im| + 1)) ^ (2 : ℝ) := by
    have h := norm_Gamma_le_rot (a := 1 - w) (by rw [hre1]; linarith) hφ0 hφ
    rw [hre1, him1] at h
    refine h.trans ?_
    have hΓ := Gamma_le_four_thirds (x := 1 - w.re) (by linarith) (by linarith)
    have hc := cos_rpow_neg_le w.im (a := 1 - w.re) (by linarith)
    have hc' : (1.25 * (|w.im| + 1)) ^ (1 - w.re) ≤ (1.25 * (|w.im| + 1)) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg w.im]) (by linarith)
    have hcp0 : 0 ≤ (Real.cos φ) ^ (-(1 - w.re)) :=
      Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by positivity) (angle_facts w.im).2.2.1)) _
    have he := Real.exp_pos (-(φ * |w.im|))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ he.le) (hc.trans hc') hcp0 (by positivity)
  have hsin : ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := by
    refine (norm_sin_le_mul _).trans (le_of_eq ?_)
    have hn : ‖(π : ℂ) * w / 2‖ = π / 2 * ‖w‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num; ring
    have him : ((π : ℂ) * w / 2).im = π * w.im / 2 := by simp
    rw [hn, him, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  have hZ : ‖zetaF (1 - w)‖ ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by
    have := norm_zetaF_le (s := 1 - w) (by rw [hre1]; linarith)
    rwa [hre1, show (1 - w - 1) = -w by ring, norm_neg] at this
  have hexp : Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2) ≤ Real.exp 1 := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have : (π / 2 - φ) * |w.im| ≤ 1 := hφt
    nlinarith
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_neg, Complex.norm_ofNat]
  have hZ0 : 0 ≤ ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) := by positivity
  have hP0 : 0 ≤ (1.25 * (|w.im| + 1)) ^ (2 : ℝ) := by positivity
  have hsw : ‖Complex.sin (π * w / 2)‖ / ‖w‖ ≤ 1.18 * (π / 2) * Real.exp (π * |w.im| / 2) := by
    rw [div_le_iff₀ hwn]
    calc ‖Complex.sin (π * w / 2)‖ ≤ 1.18 * (π / 2 * ‖w‖) * Real.exp (π * |w.im| / 2) := hsin
      _ = _ := by ring
  calc ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
        ‖Complex.sin (π * w / 2)‖ * (‖zetaF (1 - w)‖ / ‖w‖))
      = ‖w - 1‖ * (2 * ‖(2 * (π : ℂ)) ^ (-(1 - w))‖ * ‖Complex.Gamma (1 - w)‖ *
          (‖Complex.sin (π * w / 2)‖ / ‖w‖) * ‖zetaF (1 - w)‖) := by ring
    _ ≤ ‖w - 1‖ * (2 * 1 * (Real.exp (-(φ * |w.im|)) * (4 / 3) * (1.25 * (|w.im| + 1)) ^ (2 : ℝ)) *
          (1.18 * (π / 2) * Real.exp (π * |w.im| / 2)) *
          (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))) := by gcongr
    _ = 2 * (4 / 3) * 1.18 * (π / 2) * (Real.exp (-(φ * |w.im|)) * Real.exp (π * |w.im| / 2)) *
          (1.25 * (|w.im| + 1)) ^ (2 : ℝ) * ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by ring
    _ ≤ 2 * (4 / 3) * 1.18 * (π / 2) * Real.exp 1 *
          (1.25 * (|w.im| + 1)) ^ (2 : ℝ) * ‖w - 1‖ * (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) := by
        gcongr

/-- `B''_ζ(T) = 9200 (|T|+22)(1.25(|T|+11))⁹ + 20 (|T|+22)³(1.25(|T|+11))²`. -/
noncomputable def BPz2 (T : ℝ) : ℝ :=
  9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 + 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2

theorem rpow_nat_eq (x : ℝ) (n : ℕ) : x ^ (n : ℝ) = x ^ n := Real.rpow_natCast x n

theorem norm_zetaF_le_BPz2 (T : ℝ) {w : ℂ} (hw : w ∈ closedBall (2 + T * I) 10) :
    ‖zetaF w‖ ≤ BPz2 T := by
  rw [mem_closedBall, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm (w - (2 + T * I))
  have him := Complex.abs_im_le_norm (w - (2 + T * I))
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im,
    Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, add_zero] at hre him
  have hwim1 : |w.im| ≤ |T| + 10 := by
    have := abs_sub_abs_le_abs_sub w.im T; linarith [abs_sub_comm w.im T]
  have hre1 : -8 ≤ w.re := by linarith [neg_abs_le (w.re - 2)]
  have hre2 : w.re ≤ 12 := by linarith [le_abs_self (w.re - 2)]
  have hT0 := abs_nonneg T
  have hwn : ‖w‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
    have : |w.re| ≤ 12 := abs_le.2 ⟨by linarith, hre2⟩
    linarith
  have hw1 : ‖w - 1‖ ≤ |T| + 22 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have : |(w - 1).re| ≤ 11 := by simp; rw [abs_le]; constructor <;> linarith
    have h2 : |(w - 1).im| = |w.im| := by simp
    linarith
  have h1w : ‖1 - w‖ ≤ |T| + 22 := by rw [norm_sub_rev]; exact hw1
  have hpi := Real.pi_lt_d4
  have he := Real.exp_one_lt_d9
  have hA0 : 0 ≤ 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 := by positivity
  have hB0 : 0 ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by positivity
  have hq1 : 1.25 * (|w.im| + 1) ≤ 1.25 * (|T| + 11) := by linarith
  unfold BPz2
  rcases le_total w.re (-1) with hfar | hnear
  · refine (norm_zetaF_far hre1 hfar).trans ?_
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, rpow_nat_eq]
    have hP : (1.25 * (|w.im| + 1)) ^ 9 ≤ (1.25 * (|T| + 11)) ^ 9 :=
      pow_le_pow_left₀ (by positivity) hq1 9
    have : 3360 * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ 9 * ‖w - 1‖ ≤
        9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 := by
      have h0 : 0 ≤ (1.25 * (|w.im| + 1)) ^ 9 := by positivity
      calc 3360 * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ 9 * ‖w - 1‖
          ≤ 3360 * 2.7182818286 * (1.25 * (|T| + 11)) ^ 9 * (|T| + 22) := by gcongr
        _ ≤ 9200 * (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 := by
            have : (0:ℝ) ≤ (|T| + 22) * (1.25 * (|T| + 11)) ^ 9 := by positivity
            nlinarith
    linarith
  · rcases le_total w.re (1 / 4) with h | h
    · refine (norm_zetaF_near hnear h).trans ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, rpow_nat_eq]
      have hR : 3 / 4 ≤ 1 - w.re := by linarith
      have hX : ‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ 1.38 * (|T| + 22) ^ 2 := by
        have h3 : ‖1 - w‖ * ‖w‖ / (1 - w.re) ≤ (|T| + 22) * (|T| + 22) / (3 / 4) := by
          apply div_le_div₀ (by positivity) (mul_le_mul h1w hwn (norm_nonneg _) (by positivity))
            (by norm_num) hR
        nlinarith
      have hP : (1.25 * (|w.im| + 1)) ^ 2 ≤ (1.25 * (|T| + 11)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq1 2
      have : 2 * (4 / 3) * 1.18 * (π / 2) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ 2 * ‖w - 1‖ *
          (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re)) ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by
        calc 2 * (4 / 3) * 1.18 * (π / 2) * Real.exp 1 * (1.25 * (|w.im| + 1)) ^ 2 * ‖w - 1‖ *
              (‖1 - w‖ + ‖1 - w‖ * ‖w‖ / (1 - w.re))
            ≤ 2 * (4 / 3) * 1.18 * (3.1416 / 2) * 2.7182818286 * (1.25 * (|T| + 11)) ^ 2 *
                (|T| + 22) * (1.38 * (|T| + 22) ^ 2) := by gcongr
          _ ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by
              have : (0:ℝ) ≤ (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by positivity
              nlinarith
      linarith
    · refine (norm_zetaF_le (by linarith)).trans ?_
      have h3 : ‖w‖ * ‖w - 1‖ / w.re ≤ (|T| + 22) * (|T| + 22) / (1 / 4) :=
        div_le_div₀ (by positivity) (mul_le_mul hwn hw1 (norm_nonneg _) (by positivity)) (by norm_num) h
      have h5 : ‖w‖ + ‖w‖ * ‖w - 1‖ / w.re ≤ 5 * (|T| + 22) ^ 2 := by nlinarith
      have h6 : 5 * (|T| + 22) ^ 2 ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by
        have h22 : (22:ℝ) ≤ |T| + 22 := by linarith
        have h11 : (1:ℝ) ≤ (1.25 * (|T| + 11)) ^ 2 := one_le_pow₀ (by linarith)
        have : (|T| + 22) ^ 2 ≤ (|T| + 22) ^ 3 := by nlinarith [sq_nonneg (|T| + 22)]
        nlinarith [pow_nonneg (by positivity : (0:ℝ) ≤ |T| + 22) 3]
      linarith

theorem polyDatum_zeta2 : PolyDatum zetaF BPz2 10 where
  diff := differentiable_zetaF
  center_ge := zetaF_center_ge
  bound := fun T w hw => norm_zetaF_le_BPz2 T hw
  B_ge := fun T => by
    unfold BPz2
    have h1 : (1:ℝ) ≤ (1.25 * (|T| + 11)) ^ 9 := one_le_pow₀ (by linarith [abs_nonneg T])
    have h2 : (0:ℝ) ≤ 20 * (|T| + 22) ^ 3 * (1.25 * (|T| + 11)) ^ 2 := by positivity
    have h3 : (1:ℝ) ≤ 9200 * (|T| + 22) := by linarith [abs_nonneg T]
    nlinarith
  B_mono := fun T T' h => by
    unfold BPz2
    have a1 : 0 ≤ |T| + 22 := by positivity
    have a2 : 0 ≤ 1.25 * (|T| + 11) := by positivity
    have b1 : |T| + 22 ≤ |T'| + 22 := by linarith
    have b2 : 1.25 * (|T| + 11) ≤ 1.25 * (|T'| + 11) := by linarith
    have c1 := pow_le_pow_left₀ a2 b2 9
    have c2 := pow_le_pow_left₀ a2 b2 2
    have c3 := pow_le_pow_left₀ a1 b1 3
    gcongr
  growth := fun T0 m hT0 hm => by
    set r := 1 + m / T0 with hr
    have hr1 : 1 ≤ r := by rw [hr]; have := div_nonneg hm hT0.le; linarith
    have e1 : (T0 + m) + 22 ≤ r * (T0 + 22) := by
      rw [hr, add_mul, div_mul_eq_mul_div, one_mul]
      have : m ≤ m * (T0 + 22) / T0 := by rw [le_div_iff₀ hT0]; nlinarith
      linarith
    have e2 : 1.25 * ((T0 + m) + 11) ≤ r * (1.25 * (T0 + 11)) := by
      rw [hr, add_mul, div_mul_eq_mul_div, one_mul]
      have : 1.25 * m ≤ m * (1.25 * (T0 + 11)) / T0 := by rw [le_div_iff₀ hT0]; nlinarith
      linarith
    have hB : BPz2 (T0 + m) ≤ r ^ 10 * BPz2 T0 := by
      unfold BPz2
      rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ T0 + m), abs_of_nonneg hT0.le]
      have p1 : (1.25 * (T0 + m + 11)) ^ 9 ≤ r ^ 9 * (1.25 * (T0 + 11)) ^ 9 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e2 9
      have p2 : (1.25 * (T0 + m + 11)) ^ 2 ≤ r ^ 2 * (1.25 * (T0 + 11)) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e2 2
      have p3 : (T0 + m + 22) ^ 3 ≤ r ^ 3 * (T0 + 22) ^ 3 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) e1 3
      have hr5 : r ^ 5 ≤ r ^ 10 := pow_le_pow_right₀ hr1 (by norm_num)
      have q1 : 9200 * (T0 + m + 22) * (1.25 * (T0 + m + 11)) ^ 9 ≤
          r ^ 10 * (9200 * (T0 + 22) * (1.25 * (T0 + 11)) ^ 9) := by
        calc 9200 * (T0 + m + 22) * (1.25 * (T0 + m + 11)) ^ 9
            ≤ 9200 * (r * (T0 + 22)) * (r ^ 9 * (1.25 * (T0 + 11)) ^ 9) := by gcongr
          _ = r ^ 10 * (9200 * (T0 + 22) * (1.25 * (T0 + 11)) ^ 9) := by ring
      have q2 : 20 * (T0 + m + 22) ^ 3 * (1.25 * (T0 + m + 11)) ^ 2 ≤
          r ^ 10 * (20 * (T0 + 22) ^ 3 * (1.25 * (T0 + 11)) ^ 2) := by
        calc 20 * (T0 + m + 22) ^ 3 * (1.25 * (T0 + m + 11)) ^ 2
            ≤ 20 * (r ^ 3 * (T0 + 22) ^ 3) * (r ^ 2 * (1.25 * (T0 + 11)) ^ 2) := by gcongr
          _ = r ^ 5 * (20 * (T0 + 22) ^ 3 * (1.25 * (T0 + 11)) ^ 2) := by ring
          _ ≤ r ^ 10 * (20 * (T0 + 22) ^ 3 * (1.25 * (T0 + 11)) ^ 2) := by gcongr
      linarith
    have hB0 : 0 < BPz2 T0 := by unfold BPz2; positivity
    have hlog : Real.log (BPz2 (T0 + m)) ≤ 10 * Real.log r + Real.log (BPz2 T0) := by
      have e : 10 * Real.log r + Real.log (BPz2 T0) = Real.log (r ^ 10 * BPz2 T0) := by
        rw [Real.log_mul (by positivity) hB0.ne', Real.log_pow]; push_cast; ring
      rw [e]
      exact Real.log_le_log (by unfold BPz2; positivity) hB
    have hlr : Real.log r ≤ m / T0 := by
      have := Real.log_le_sub_one_of_pos (show 0 < r by linarith); rw [hr] at this ⊢; linarith
    rw [Real.log_div (by unfold BPz2; positivity) (by norm_num), Real.log_div hB0.ne' (by norm_num)]
    have : 10 * m / T0 = 10 * (m / T0) := by ring
    linarith
  κ_nonneg := by norm_num

end TernaryGoldbach.Explicit


