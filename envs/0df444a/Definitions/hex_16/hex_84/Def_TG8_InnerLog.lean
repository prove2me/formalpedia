-- Prove2me | Definitions.hex_16.hex_84.Def_TG8_InnerLog
-- name    : TG8_InnerLog
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T01:59:38.552966+00:00
-- url     : https://prove2.me/theorems/16847737-e926-52d4-9252-7c1cfdae2a31
-- title:
--   Type I port chunk 8_InnerLog
-- statement:
--   Ported chunk of the calr3/ternary-goldbach type I formalization (Lean 4.35 upstream, ported to 4.33).
-- source:
--   https://github.com/calr3/ternary-goldbach

import Definitions.hex_49.hex_3b.Def_TG7_InnerSums
import Mathlib
open MeasureTheory
open scoped BigOperators Classical

-- ==== MinorArcs/InnerSumsGen.lean ====

/-!
# Inner sums for a general smoothing function

The results of `MinorArcs/InnerSums.lean` (the bounds [H, (4.36)] on `T_{m,∘}` and the Poisson
main term [H, (4.33)–(4.34)]) for any continuous, compactly supported `g : ℝ → ℝ` with
`|g|₁ ≤ N`, total variation `≤ V` and `(2πt)² |ĝ(t)| ≤ K` (`SmoothData g N V K`).
Lemma 4.2.3 applies them to `g = η_(x/m)`, `η_(ρ)(t) = log(ρt) η₂(t)` [H, (4.38)].

Proved, with no `sorry`.
-/

open Complex MeasureTheory Real FourierTransform

namespace TernaryGoldbach.MinorArcs

/-- The hypotheses on a smoothing function in [H, Ch. 4]. -/
structure SmoothData (g : ℝ → ℝ) (N V K : ℝ) : Prop where
  cont : Continuous g
  supp : HasCompactSupport g
  l1 : ∫ t, |g t| ≤ N
  V0 : 0 ≤ V
  var : eVariationOn g Set.univ ≤ ENNReal.ofReal V
  four : ∀ t, (2 * π * t) ^ 2 * ‖𝓕 (fun u => (g u : ℂ)) t‖ ≤ K

/-- `T_{m,∘}(α)` for the smoothing `g`: `∑_{n odd} e(αmn) g(mn/x)`. -/
noncomputable def ToddG (g : ℝ → ℝ) (α x : ℝ) (m : ℕ) : ℂ :=
  ∑' r : ℤ, e (α * m * (2 * r + 1)) * (g (m * (2 * r + 1) / x) : ℂ)

noncomputable def foddG (g : ℝ → ℝ) (x : ℝ) (m : ℕ) (u : ℝ) : ℂ := (g (2 * m / x * u + m / x) : ℂ)

/-- `ĝ` as a function `ℝ → ℂ`. -/
noncomputable def ghat (g : ℝ → ℝ) (t : ℝ) : ℂ := 𝓕 (fun u => (g u : ℂ)) t

namespace SmoothData

variable {g : ℝ → ℝ} {N V K : ℝ} (hg : SmoothData g N V K)
include hg

theorem K_nonneg : 0 ≤ K := le_trans (by positivity) (hg.four 1)

theorem norm_ghat_le (t : ℝ) (ht : t ≠ 0) : ‖ghat g t‖ ≤ K / (2 * π * t) ^ 2 := by
  have h := hg.four t
  rw [le_div_iff₀ (by positivity)]; rw [mul_comm]; exact h

theorem norm_ghat_le_l1 (t : ℝ) : ‖ghat g t‖ ≤ N := by
  rw [ghat, fourier_eq_integral_e]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_ |>.trans hg.l1)
  simp_rw [norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]

omit hg in
theorem ToddG_eq (α x : ℝ) (m : ℕ) :
    ToddG g α x m = e (α * m) * ∑' r : ℤ, foddG g x m r * e (2 * α * m * r) := by
  rw [ToddG, ← tsum_mul_left]
  refine tsum_congr fun r => ?_
  simp only [foddG]
  rw [show (2 * m / x * (r : ℝ) + m / x) = m * (2 * r + 1) / x by ring,
    show α * m * (2 * r + 1) = α * m + 2 * α * m * r by ring, e_add]
  ring

variable {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m)
include hx hm

omit hx hm in
theorem continuous_foddG : Continuous (foddG g x m) :=
  continuous_ofReal.comp (hg.cont.comp (by fun_prop))

theorem hasCompactSupport_foddG : HasCompactSupport (foddG g x m) := by
  have h1 : HasCompactSupport (fun u => (g u : ℂ)) :=
    hg.supp.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
  have h2 := (h1.comp_homeomorph (Homeomorph.addRight (m / x : ℝ))).comp_homeomorph
    (Homeomorph.mulLeft₀ (2 * m / x : ℝ) (lam_pos hx hm).ne')
  convert h2 using 1
  funext u; simp [foddG, Function.comp]

theorem variation_foddG : eVariationOn (foddG g x m) Set.univ ≤ ENNReal.ofReal V := by
  have h1 : eVariationOn (foddG g x m) Set.univ ≤
      eVariationOn (fun u => (g u : ℂ)) Set.univ :=
    eVariationOn.comp_le_of_monotoneOn (fun u => (g u : ℂ)) (s := Set.univ)
      (t := Set.univ) (fun u => 2 * m / x * u + m / x)
      (fun a _ b _ hab => by have := lam_pos hx hm; simp only; nlinarith) (Set.mapsTo_univ _ _)
  have hLip : LipschitzOnWith 1 (fun t : ℝ => (t : ℂ)) Set.univ := by
    intro a _ b _
    simp only [edist_dist, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, Real.dist_eq, ENNReal.coe_one, one_mul]
    exact le_rfl
  have h2 : eVariationOn (fun u => (g u : ℂ)) Set.univ ≤ 1 * eVariationOn g Set.univ :=
    LipschitzOnWith.comp_eVariationOn_le (f := fun t : ℝ => (t : ℂ)) (t := Set.univ)
      hLip (Set.mapsTo_univ _ _)
  rw [one_mul] at h2
  exact h1.trans (h2.trans hg.var)

theorem integral_norm_foddG : ∫ u, ‖foddG g x m u‖ ≤ x / (2 * m) * N := by
  simp only [foddG, Complex.norm_real, Real.norm_eq_abs]
  rw [integral_comp_affine (fun t => |g t|) (lam_pos hx hm), smul_eq_mul]
  have : (2 * (m : ℝ) / x)⁻¹ = x / (2 * m) := by rw [inv_div]
  rw [this]
  exact mul_le_mul_of_nonneg_left hg.l1 (by have := lam_pos hx hm; positivity)

theorem fourier_bound_foddG (t : ℝ) :
    (2 * π * t) ^ 2 * ‖𝓕 (foddG g x m) t‖ ≤ 2 * m / x * K := by
  have hl := lam_pos hx hm
  have h := hg.four (t / (2 * m / x))
  have e1 : 𝓕 (foddG g x m) t = 𝓕 (fun u => (g (2 * m / x * u + m / x) : ℂ)) t := rfl
  rw [e1, norm_fourier_comp_affine (fun u => (g u : ℂ)) hl]
  have : (2 * π * t) ^ 2 * ((2 * m / x)⁻¹ * ‖𝓕 (fun u => (g u : ℂ)) (t / (2 * m / x))‖) =
      2 * m / x * ((2 * π * (t / (2 * m / x))) ^ 2 * ‖𝓕 (fun u => (g u : ℂ)) (t / (2 * m / x))‖) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left h hl.le

/-- **[H, (4.36)]** for the smoothing `g`. -/
theorem norm_ToddG_le (α : ℝ) :
    ‖ToddG g α x m‖ ≤ x / (2 * m) * N + V / 2 ∧
    (Real.sin (2 * π * m * α) ≠ 0 →
      ‖ToddG g α x m‖ ≤ V / 2 / |Real.sin (2 * π * m * α)| ∧
      ‖ToddG g α x m‖ ≤ m / x * (K / 2) / Real.sin (2 * π * m * α) ^ 2) := by
  have hsin : π * (2 * α * m) = 2 * π * m * α := by ring
  rw [ToddG_eq, norm_mul, norm_e, one_mul]
  refine ⟨?_, fun hs => ⟨?_, ?_⟩⟩
  · obtain ⟨hsumm, hle⟩ := tsum_norm_le_variation hg.continuous_foddG
      (hg.hasCompactSupport_foddG hx hm) hg.V0 (hg.variation_foddG hx hm)
    have h2 := hg.integral_norm_foddG hx hm
    refine le_trans ?_ (hle.trans (by linarith))
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr fun r => ?_))
    · exact hsumm.congr fun r => by rw [norm_mul, norm_e, mul_one]
    · rw [norm_mul, norm_e, mul_one]
  · have := norm_tsum_le_variation (hg.hasCompactSupport_foddG hx hm) hg.V0
      (hg.variation_foddG hx hm) (α := 2 * α * m) (by rwa [hsin])
    rw [hsin] at this
    refine this.trans (le_of_eq ?_); ring
  · have := norm_tsum_le_of_fourier_bound hg.continuous_foddG
      (hg.hasCompactSupport_foddG hx hm) (hg.fourier_bound_foddG hx hm) (α := 2 * α * m)
      (by rwa [hsin])
    rw [hsin] at this
    refine this.trans (le_of_eq ?_); ring

end SmoothData

/-- **The main term of [H, (4.33)–(4.34)]**: for `m = qm'` with `m'` odd and `|δ|m/x ≤ 1/2`,
`T_{m,∘}(α) = κ'((x/2m) ĝ(-δ/2) + E)` with `|E| ≤ (m/x)(K/2π²)(π² - 4)`. -/
theorem ToddG_main {g : ℝ → ℝ} {N V K : ℝ} (hg : SmoothData g N V K) {α x δ : ℝ} {a k₀ : ℤ} {q m' : ℕ} (hx : 0 < x) (hq : 1 ≤ q) (hm' : Odd m')
    (h2α : 2 * α = a / q + δ / x + k₀) (hr : |δ * (q * m' : ℕ) / x| ≤ 1 / 2) :
    ∃ E : ℂ, ToddG g α x (q * m') = e ((a + k₀ * q) / 2) *
        ((x / (2 * (q * m' : ℕ)) : ℝ) * ghat g (-(δ / 2)) + E) ∧
      ‖E‖ ≤ (q * m' : ℕ) / x * (K / (2 * π ^ 2)) * (π ^ 2 - 4) := by
  set m : ℕ := q * m' with hmdef
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by
    obtain ⟨j, rfl⟩ := hm'; omega))
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
  set β : ℝ := δ * m / (2 * x)
  set ρ : ℝ := δ * m / x
  set h : ℝ → ℂ := fun u => e (β * (2 * u + 1)) * (g (m * (2 * u + 1) / x) : ℂ)
  -- Step A: the phase.
  have hA : ToddG g α x m = e ((a + k₀ * q) / 2) * ∑' r : ℤ, h r := by
    rw [ToddG, ← tsum_mul_left]
    refine tsum_congr fun r => ?_
    simp only [h, hmdef]; rw [e_phase hx hq hm' h2α r]; ring
  -- Step C: the Fourier transform of `h`.
  set G : ℝ → ℂ := fun v => (g (m / x * v + 0) : ℂ) * e (β * v)
  have hhG : h = fun u => G (2 * u + 1) := by
    funext u; simp only [h, G]; rw [show (m : ℝ) / x * (2 * u + 1) + 0 = m * (2 * u + 1) / x by ring]
    ring
  have hlam : (0 : ℝ) < m / x := by positivity
  have hF : ∀ k : ℤ, 𝓕 h k =
      (x / (2 * m) : ℝ) * (e (k / 2) * ghat g (k * x / (2 * m) - δ / 2)) := by
    intro k
    rw [hhG, fourier_comp_affine G two_pos 1 k]
    simp only [G]
    rw [fourier_mul_e (fun v => (g (m / x * v + 0) : ℂ)) β,
      fourier_comp_affine (fun u => (g u : ℂ)) hlam 0, zero_mul, zero_div, e_zero, one_mul]
    have : ((k : ℝ) / 2 - β) / (m / x) = k * x / (2 * m) - δ / 2 := by
      simp only [β]; field_simp
    rw [this, ghat]
    push_cast
    field_simp
  -- Step D: bounds on the non-zero frequencies.
  set C : ℝ := m / x * (K / (2 * π ^ 2))
  have hρ : |ρ| ≤ 1 / 2 := by simpa [ρ, hmdef] using hr
  have hkρ : ∀ k : ℤ, k ≠ 0 → (k : ℝ) - ρ ≠ 0 := by
    intro k hk h0
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have : (k : ℝ) = ρ := by linarith
    rw [this] at hk1; linarith
  have hbound : ∀ k : ℤ, k ≠ 0 → ‖𝓕 h k‖ ≤ C * (1 / ((k : ℝ) - ρ) ^ 2) := by
    intro k hk
    rw [hF k, norm_mul, norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    have ht : (k : ℝ) * x / (2 * m) - δ / 2 = x / (2 * m) * ((k : ℝ) - ρ) := by
      simp only [ρ]; field_simp
    have hne : (k : ℝ) * x / (2 * m) - δ / 2 ≠ 0 := by
      rw [ht]; exact mul_ne_zero (by positivity) (hkρ k hk)
    refine (mul_le_mul_of_nonneg_left (hg.norm_ghat_le _ hne) (by positivity)).trans
      (le_of_eq ?_)
    rw [ht]; simp only [C]
    have := hkρ k hk
    field_simp
  obtain ⟨hs, hsle⟩ := tsum_inv_sq_sub_le hρ
  have hsummF : Summable fun k : ℤ => 𝓕 h k := by
    refine Summable.of_norm_bounded (g := fun k : ℤ => (if k = 0 then ‖𝓕 h 0‖ else 0) +
      C * (if k = 0 then 0 else 1 / ((k : ℝ) - ρ) ^ 2)) ?_ ?_
    · exact (summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp at hk; simp [hk])).add
        (hs.mul_left C)
    · intro k
      by_cases hk : k = 0
      · subst hk; simp
      · simp only [hk, ite_false, zero_add]; exact hbound k hk
  -- Step B: Poisson summation.
  have hcont : Continuous h := by
    simp only [h]
    exact (continuous_e.comp (by fun_prop)).mul
      (continuous_ofReal.comp (hg.cont.comp (by fun_prop)))
  have hcs : HasCompactSupport h := by
    have h1 : HasCompactSupport (fun u => (g u : ℂ)) :=
      hg.supp.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
    have h2 := (h1.comp_homeomorph (Homeomorph.addRight (m / x : ℝ))).comp_homeomorph
      (Homeomorph.mulLeft₀ (2 * m / x : ℝ) (by positivity))
    have h3 : HasCompactSupport fun u : ℝ => (g (m * (2 * u + 1) / x) : ℂ) := by
      convert h2 using 1 <;> first | rfl | (funext u; simp only [Function.comp]) | ring | simp_all
      congr 2; simp; ring
    simp only [h]; exact h3.mul_left
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hcont one_lt_two
    (isBigO_of_hasCompactSupport hcs 2) hsummF 0
  simp only [zero_add, QuotientAddGroup.mk_zero, fourier_eval_zero, mul_one] at hP
  -- Step F: separate the zero frequency.
  refine ⟨∑' k : ℤ, if k = 0 then 0 else 𝓕 h k, ?_, ?_⟩
  · rw [hA, hP, hsummF.tsum_eq_add_tsum_ite 0, hF 0]
    congr 2
    simp only [Int.cast_zero, zero_div, e_zero, one_mul, zero_mul, zero_sub]
  · have hsn : Summable fun k : ℤ => ‖if k = 0 then (0 : ℂ) else 𝓕 h k‖ := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) (hs.mul_left C)
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ite_false]; exact hbound k hk
    refine (norm_tsum_le_tsum_norm hsn).trans ?_
    refine (hsn.tsum_le_tsum (fun k => ?_) (hs.mul_left C)).trans ?_
    · by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ite_false]; exact hbound k hk
    · rw [tsum_mul_left]
      have hC : 0 ≤ C := by simp only [C]; have := hg.K_nonneg; positivity
      exact mul_le_mul_of_nonneg_left hsle hC

end TernaryGoldbach.MinorArcs
-- ==== MinorArcs/Eta2Log.lean ====

/-!
# The smoothing functions `η_(ρ)(t) = log(ρt) η₂(t)` [H, (4.38), (6.2), App. B.2]

For `ρ ≥ 4`: continuity, compact support, `|η_(ρ)|₁ ≤ log ρ`, total variation
`≤ log ρ · |η₂'|₁` ([H, Lemma B.2.1]), `η̂_(ρ) = (log·η₂)^ + log ρ · η̂₂`, and
`smoothData_eta2log`: [H, (4.38)].  The bound `|η̂_(ρ)''|_∞ ≤ 31.521 log ρ` ([H, Lemma B.2.3]) is
`eta2log_fourier_bound`: the case `ρ = 4` is analytic (`norm_eta2log4_le`), and `ρ > 4` follows
from it and (B.6).
-/

open Real MeasureTheory FourierTransform

namespace TernaryGoldbach.MinorArcs

open TernaryGoldbach.Helfgott (eta2)

/-- `η_(ρ)(t) = log(ρt) η₂(t)`. -/
noncomputable def eta2log (ρ t : ℝ) : ℝ := Real.log (ρ * t) * eta2 t

variable {ρ : ℝ} (hρ : 4 ≤ ρ)
include hρ

omit hρ in
theorem eta2log_eq_clamp (t : ℝ) : eta2log ρ t = Real.log (ρ * max t (1 / 8)) * eta2 t := by
  unfold eta2log
  rcases le_or_gt t (1 / 8) with h | h
  · rw [Helfgott.eta2_eq_zero (fun h' => by linarith [h'.1]), mul_zero, mul_zero]
  · rw [max_eq_left h.le]

theorem continuous_eta2log : Continuous (eta2log ρ) := by
  have : eta2log ρ = fun t => Real.log (ρ * max t (1 / 8)) * eta2 t := funext eta2log_eq_clamp
  rw [this]
  refine Continuous.mul ?_ Helfgott.continuous_eta2
  exact (continuous_const.mul (continuous_id.max continuous_const)).log fun t =>
    (mul_pos (by linarith) (lt_of_lt_of_le (by norm_num) (le_max_right t _))).ne'

omit hρ in
theorem hasCompactSupport_eta2log : HasCompactSupport (eta2log ρ) :=
  Helfgott.hasCompactSupport_eta2.mul_left

theorem abs_eta2log_le (t : ℝ) : |eta2log ρ t| ≤ Real.log ρ * eta2 t := by
  unfold eta2log
  by_cases ht : t ∈ Set.Ioo (1 / 4 : ℝ) 1
  · have h1 : 1 ≤ ρ * t := by nlinarith [ht.1]
    have h2 : ρ * t ≤ ρ := by nlinarith [ht.2]
    rw [abs_mul, abs_of_nonneg (Real.log_nonneg h1), abs_of_nonneg (Helfgott.eta2_nonneg t)]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) h2) (Helfgott.eta2_nonneg t)
  · rw [Helfgott.eta2_eq_zero ht]; simp

theorem integral_abs_eta2log_le : ∫ t, |eta2log ρ t| ≤ Real.log ρ := by
  have hint : Integrable (fun t => Real.log ρ * eta2 t) :=
    (continuous_const.mul Helfgott.continuous_eta2).integrable_of_hasCompactSupport
      Helfgott.hasCompactSupport_eta2.mul_left
  calc ∫ t, |eta2log ρ t| ≤ ∫ t, Real.log ρ * eta2 t :=
        integral_mono ((continuous_eta2log hρ).abs.integrable_of_hasCompactSupport
          hasCompactSupport_eta2log.abs) hint (abs_eta2log_le hρ)
    _ = Real.log ρ * ∫ t, |eta2 t| := by
        rw [integral_const_mul]; congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun t =>
          (abs_of_nonneg (Helfgott.eta2_nonneg t)).symm)
    _ = Real.log ρ := by rw [Helfgott.integral_abs_eta2, mul_one]

theorem monotoneOn_eta2log : MonotoneOn (eta2log ρ) (Set.Icc (1 / 4) (1 / 2)) := by
  intro s hs t ht hst
  unfold eta2log
  rw [Helfgott.eta2_eq_left hs.1 hs.2, Helfgott.eta2_eq_left ht.1 ht.2]
  have hs0 : 0 < s := by linarith [hs.1]
  have h1 : 0 ≤ Real.log (ρ * s) := Real.log_nonneg (by nlinarith [hs.1])
  have h2 : 0 ≤ 4 * Real.log (4 * s) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * s by linarith [hs.1]); linarith
  have h3 : Real.log (ρ * s) ≤ Real.log (ρ * t) := Real.log_le_log (by positivity) (by nlinarith)
  have h4 : 4 * Real.log (4 * s) ≤ 4 * Real.log (4 * t) := by
    have := Real.log_le_log (by positivity) (show 4 * s ≤ 4 * t by linarith); linarith
  exact mul_le_mul h3 h4 h2 (h1.trans h3)

theorem antitoneOn_eta2log : AntitoneOn (eta2log ρ) (Set.Icc (1 / 2) 1) := by
  intro s hs t ht hst
  unfold eta2log
  rw [Helfgott.eta2_eq_right hs.1 hs.2, Helfgott.eta2_eq_right ht.1 ht.2]
  have hs0 : 0 < s := by linarith [hs.1]
  have ht0 : 0 < t := by linarith [ht.1]
  -- With `A = log ρ`, `u = -log s ≥ v = -log t ≥ 0`, `u ≤ log 2 ≤ A/2`: `(A-v)v ≤ (A-u)u`.
  set A := Real.log ρ
  set u := -Real.log s
  set v := -Real.log t
  have hA : 2 * Real.log 2 ≤ A := by
    have := Real.log_le_log (by norm_num) hρ
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at this; push_cast at this; linarith
  have hu : u ≤ Real.log 2 := by
    simp only [u]
    have := Real.log_le_log (by norm_num) (show (1 / 2 : ℝ) ≤ s from hs.1)
    rw [one_div, Real.log_inv] at this; linarith
  have hvu : v ≤ u := by simp only [u, v]; linarith [Real.log_le_log hs0 hst]
  have hv0 : 0 ≤ v := by simp only [v]; linarith [Real.log_nonpos ht0.le ht.2]
  have es : Real.log (ρ * s) * (-4 * Real.log s) = 4 * ((A - u) * u) := by
    rw [Real.log_mul (by linarith) hs0.ne']; simp only [A, u]; ring
  have et : Real.log (ρ * t) * (-4 * Real.log t) = 4 * ((A - v) * v) := by
    rw [Real.log_mul (by linarith) ht0.ne']; simp only [A, v]; ring
  rw [es, et]
  nlinarith

/-- **[H, Lemma B.2.1]**: the total variation of `η_(ρ)` is `8 log 2 · log(ρ/2) ≤ log ρ · |η₂'|₁`. -/
theorem eVariationOn_eta2log_le :
    eVariationOn (eta2log ρ) Set.univ ≤ ENNReal.ofReal (eta2'L1 * Real.log ρ) := by
  set f := eta2log ρ
  set φ : ℝ → ℝ := fun t => max (1 / 4) (min t 1)
  have hφ : MonotoneOn φ Set.univ := fun s _ t _ hst => max_le_max le_rfl (min_le_min hst le_rfl)
  have h0 : ∀ t, t ∉ Set.Ioo (1 / 4 : ℝ) 1 → f t = 0 := fun t ht => by
    simp only [f, eta2log]; rw [Helfgott.eta2_eq_zero ht, mul_zero]
  have hcomp : f ∘ φ = f := by
    funext t
    simp only [Function.comp, φ]
    rcases le_or_gt t (1 / 4) with h | h
    · rw [min_eq_left (by linarith), max_eq_left h, h0 _ (fun h' => by linarith [h'.1]),
        h0 _ (fun h' => by linarith [h'.1])]
    rcases le_or_gt t 1 with h' | h'
    · rw [min_eq_left h', max_eq_right h.le]
    · rw [min_eq_right h'.le, max_eq_right (by norm_num), h0 _ (fun h'' => by linarith [h''.2]),
        h0 _ (fun h'' => by linarith [h''.2])]
  have himg : φ '' Set.univ = Set.Icc (1 / 4) 1 := by
    ext y; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Icc, φ]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
    · rintro ⟨h1, h2⟩; exact ⟨y, by rw [min_eq_left h2, max_eq_right h1]⟩
  have h1 := eVariationOn.comp_eq_of_monotoneOn f φ hφ
  rw [hcomp, himg] at h1
  rw [h1]
  have hsplit := eVariationOn.Icc_add_Icc f (s := Set.univ) (a := 1 / 4) (b := 1 / 2) (c := 1)
    (by norm_num) (by norm_num) (Set.mem_univ _)
  simp only [Set.univ_inter] at hsplit
  rw [← hsplit]
  have hL := (monotoneOn_eta2log hρ).eVariationOn_eq (a := 1 / 4) (b := 1 / 2)
    ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  rw [Set.inter_self] at hL
  set ψ : ℝ → ℝ := fun t => 3 / 2 - t
  have hψ : AntitoneOn ψ (Set.Icc (1 / 2) 1) := fun s _ t _ hst => by simp only [ψ]; linarith
  have hR := eVariationOn.comp_eq_of_antitoneOn f ψ hψ
  have himg2 : ψ '' Set.Icc (1 / 2) 1 = Set.Icc (1 / 2) 1 := by
    ext y; simp only [Set.mem_image, Set.mem_Icc, ψ]
    constructor
    · rintro ⟨t, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; exact ⟨3 / 2 - y, ⟨by linarith, by linarith⟩, by ring⟩
  rw [himg2] at hR
  have hmono : MonotoneOn (f ∘ ψ) (Set.Icc (1 / 2) 1) := by
    intro s hs t ht hst
    simp only [Function.comp, ψ]
    exact antitoneOn_eta2log hρ ⟨by linarith [ht.2], by linarith [ht.1]⟩
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)
  have hR2 := hmono.eVariationOn_eq (a := 1 / 2) (b := 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
  rw [Set.inter_self, hR] at hR2
  rw [hL, hR2]
  simp only [Function.comp, ψ, f]
  rw [show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num, show (3 / 2 - 1 : ℝ) = 1 / 2 by norm_num]
  have hf14 : eta2log ρ (1 / 4) = 0 := h0 _ (fun h => by norm_num at h)
  have hf1 : eta2log ρ 1 = 0 := h0 _ (fun h => by norm_num at h)
  have hf12 : eta2log ρ (1 / 2) = Real.log (ρ / 2) * (4 * Real.log 2) := by
    simp only [eta2log]
    rw [Helfgott.eta2_eq_left (by norm_num) le_rfl, show ρ * (1 / 2) = ρ / 2 by ring,
      show (4 : ℝ) * (1 / 2) = 2 by norm_num]
  rw [hf14, hf1, hf12, sub_zero, ← ENNReal.ofReal_add (by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ρ / 2 by linarith)
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity) (by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ρ / 2 by linarith)
    have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h1 : Real.log (ρ / 2) ≤ Real.log ρ := Real.log_le_log (by linarith) (by linarith)
  have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  unfold eta2'L1
  nlinarith


theorem eta2log_eq_add (u : ℝ) : eta2log ρ u = Real.log u * eta2 u + Real.log ρ * eta2 u := by
  unfold eta2log
  by_cases hu : u ∈ Set.Ioo (1 / 4 : ℝ) 1
  · rw [Real.log_mul (by linarith) (by linarith [hu.1])]; ring
  · rw [Helfgott.eta2_eq_zero hu]; ring

/-- `η̂_(ρ) = (log·η₂)^ + log ρ · η̂₂`. -/
theorem ghat_eta2log (t : ℝ) :
    ghat (eta2log ρ) t = ghat (fun u => Real.log u * eta2 u) t + Real.log ρ * eta2hat t := by
  have hint1 : Integrable (fun v => e (-(v * t)) * (eta2log ρ v : ℂ)) :=
    ((continuous_e.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp (continuous_eta2log hρ))
      ).integrable_of_hasCompactSupport (hasCompactSupport_eta2log.comp_left
        (g := fun s : ℝ => (s : ℂ)) (by simp)).mul_left
  have hint2 : Integrable (fun v => e (-(v * t)) * (eta2 v : ℂ)) :=
    ((continuous_e.comp (by fun_prop)).mul (Complex.continuous_ofReal.comp Helfgott.continuous_eta2)
      ).integrable_of_hasCompactSupport (Helfgott.hasCompactSupport_eta2.comp_left
        (g := fun s : ℝ => (s : ℂ)) (by simp)).mul_left
  have hfun : (fun v => e (-(v * t)) * ((Real.log v * eta2 v : ℝ) : ℂ)) =
      fun v => e (-(v * t)) * (eta2log ρ v : ℂ) - (Real.log ρ : ℂ) * (e (-(v * t)) * (eta2 v : ℂ)) := by
    funext v; rw [eta2log_eq_add hρ]; push_cast; ring
  rw [ghat, ghat, eta2hat, fourier_eq_integral_e, fourier_eq_integral_e, fourier_eq_integral_e, hfun,
    integral_sub hint1 (hint2.const_mul _), integral_const_mul]
  ring

/-- **[H, Lemma B.2.3, (B.11)]**: `|η̂_(ρ)''|_∞ ≤ 31.521 log ρ` for `ρ ≥ 4`, written as
`(2πt)² |η̂_(ρ)(t)| ≤ c₀ log ρ`. By `ghat_eta2log`, `η̂_(ρ) = (log·η₂)^ + log ρ · η̂₂`. For `ρ = 4`,
`(2πt)² |η̂_(4)| ≤ 48 log 2 = 24 log 4` (`norm_eta2log4_le`, two integrations by parts, no numerics).
For `ρ > 4`, the extra `(log ρ − log 4) η̂₂` is bounded by (B.6) (`eta2_fourier_bound'`). -/
theorem eta2log_fourier_bound (t : ℝ) :
    (2 * π * t) ^ 2 * ‖𝓕 (fun u => (eta2log ρ u : ℂ)) t‖ ≤ c₀ * Real.log ρ := by
  have h4 := ghat_eta2log (ρ := 4) le_rfl t
  have hρt := ghat_eta2log hρ t
  set A := eta2hat t
  set B := ghat (fun u => Real.log u * eta2 u) t
  have hA : (2 * π * t) ^ 2 * ‖A‖ ≤ c₀ := eta2_fourier_bound' t
  have hk : ‖((2 * π * t) ^ 2 : ℂ)‖ = (2 * π * t) ^ 2 := by
    rw [show ((2 * π * t) ^ 2 : ℂ) = (((2 * π * t) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h48 : (2 * π * t) ^ 2 * ‖B + (Real.log 4 : ℂ) * A‖ ≤ 48 * Real.log 2 := by
    have h := norm_eta2log4_le t
    have e : 𝓕 (fun u => ((Real.log (4 * u) * eta2 u : ℝ) : ℂ)) t = ghat (eta2log 4) t := rfl
    rw [e, h4, norm_mul, hk] at h
    exact h
  have hL : Real.log 4 ≤ Real.log ρ := Real.log_le_log (by norm_num) hρ
  have hL4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hsplit : B + (Real.log ρ : ℂ) * A = (B + (Real.log 4 : ℂ) * A) +
      ((Real.log ρ - Real.log 4 : ℝ) : ℂ) * A := by push_cast; ring
  have hn : ‖B + (Real.log ρ : ℂ) * A‖ ≤ ‖B + (Real.log 4 : ℂ) * A‖ +
      (Real.log ρ - Real.log 4) * ‖A‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  show (2 * π * t) ^ 2 * ‖ghat (eta2log ρ) t‖ ≤ c₀ * Real.log ρ
  rw [hρt]
  have hk0 : 0 ≤ (2 * π * t) ^ 2 := by positivity
  calc (2 * π * t) ^ 2 * ‖B + (Real.log ρ : ℂ) * A‖
      ≤ (2 * π * t) ^ 2 * ‖B + (Real.log 4 : ℂ) * A‖ +
          (Real.log ρ - Real.log 4) * ((2 * π * t) ^ 2 * ‖A‖) := by
        have := mul_le_mul_of_nonneg_left hn hk0; nlinarith
    _ ≤ 48 * Real.log 2 + (Real.log ρ - Real.log 4) * c₀ := by
        have := mul_le_mul_of_nonneg_left hA (by linarith : 0 ≤ Real.log ρ - Real.log 4)
        linarith
    _ ≤ c₀ * Real.log ρ := by unfold c₀; nlinarith

/-- `η_(ρ)` satisfies [H, (4.38)]. -/
theorem smoothData_eta2log : SmoothData (eta2log ρ) (Real.log ρ) (eta2'L1 * Real.log ρ)
    (c₀ * Real.log ρ) :=
  ⟨continuous_eta2log hρ, hasCompactSupport_eta2log, integral_abs_eta2log_le hρ,
    by have := eta2'L1_pos; have := Real.log_nonneg (show (1 : ℝ) ≤ ρ by linarith); positivity,
    eVariationOn_eta2log_le hρ, eta2log_fourier_bound hρ⟩

end TernaryGoldbach.MinorArcs


