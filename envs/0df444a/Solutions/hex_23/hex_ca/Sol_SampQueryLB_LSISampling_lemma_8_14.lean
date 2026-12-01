-- Prove2me | solution 1 for SampQueryLB.LSISampling.lemma_8_14
-- status  : ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-12-01T00:28:36.77244+00:00
-- url     : https://prove2.me/submissions/eed72b87-a9ca-423f-b0bd-a40314acc972

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_ed.hex_7b.Def_SampQueryLB_WarmSLC_Experiments
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap
import Definitions.hex_b3.hex_80.Def_SampQueryLB_LSISampling_AngularLaw
import Theorems.hex_ce.hex_ae.Thm_GaussianLSI_gaussian_logSobolev_W12_pi
import Theorems.hex_09.hex_3c.Thm_SampQueryLB_LSISampling_lemma_8_2
import Theorems.hex_d9.hex_2a.Thm_SampQueryLB_LSISampling_lemma_8_5
import Theorems.hex_01.hex_e2.Thm_SampQueryLB_LSISampling_lemma_8_6
import Theorems.hex_3b.hex_4d.Thm_SampQueryLB_LSISampling_lemma_8_17

/-!
# Lemma 8.14 — angular log-Sobolev inequalities

Direct proof. The imported results are

* `lemma_8_2` — the hinge `h_t` is smooth, even, `0 ≤ h_t ≤ 4t²` and `|h_t - ĥ_t| ≤ 2η`;
* `lemma_8_5` — the law of the latitude `s = √d u·θ` under `γ₀` has density `q_d`, with
  `q_d ≤ e^{5/d} φ`, `0.99 φ ≤ q_d ≤ 1.01 φ` on `[-3t, 3t]`, and
  `c₋ e^{-t²/2}/t ≤ p_d(t) ≤ c₊ e^{-t²/2}/t`;
* `lemma_8_6` — `1 ≤ Z_β ≤ 3.1` for the angular normalizers;
* `lemma_8_17` — the two Gaussian integral estimates behind the Hardy quantity;
* `GaussianLSI.gaussian_logSobolev_W12_pi` — the Gaussian log-Sobolev inequality.

On the unit sphere write `θ = c(s) u + σ(s) ι η` with latitude `s ∈ (-√d, √d)`,
`c(s) = s/√d`, `σ(s) = √(1 - s²/d)` and `η` in the unit sphere of `u^⊥ ≅ ℝ^{d-1}`. Under the
tilted law `σ_β ∝ e^{β h_t(s)} ω` the pair `(s, η)` is a product: `s` has density
`ρ_β = e^{β h_t} q_d / Z_β` and `η` is uniform. The entropy of `f²` is subadditive over
this product. Along a meridian the one-dimensional weighted log-Sobolev inequality with weight
`d - s²` holds with constant `4B`, where `B` bounds the Hardy quantity
`T_β(x) log(e⁹/T_β(x)) J_β(x)`; the three regimes `x ≤ t`, `t ≤ x ≤ 3t`, `x ≥ 3t` give
`B ≤ C e^{t²/2}/(t d) ≤ C' R_t/d`. On a fiber the uniform sphere `S^{d-2}` satisfies
`LSI` with constant `300/(d-1)` (obtained from the Gaussian inequality by a radial cutoff).
The two energies add up to at most the tangential energy on `S^{d-1}`. The radius `r` is
restored by scaling.
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.LSISampling.AngularLSI

section

variable {d : ℕ}

/-! ### Two elementary inequalities for the logarithm -/

theorem log_one_add_ge {y : ℝ} (hy : |y| ≤ 1 / 2) :
    y - y ^ 2 / 2 - 2 * |y| ^ 3 ≤ Real.log (1 + y) := by
  have h1 : |(-y)| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le h1 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, abs_neg] at h
  have e : (1 : ℝ) - -y = 1 + y := by ring
  rw [e] at h
  have ha : 0 ≤ |y| ^ 3 := by positivity
  have h2 : |y| ^ (2 + 1) / (1 - |y|) ≤ 2 * |y| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have e3 : |y| ^ (2 + 1) = |y| ^ 3 := by norm_num
    rw [e3]
    nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ 1 - 2 * |y|)]
  have h3 := (abs_le.mp (h.trans h2)).1
  norm_num at h3
  linarith

theorem sq_mul_log_ge {y : ℝ} (hy : |y| ≤ 1 / 2) :
    2 * y + 3 * y ^ 2 - 10 * |y| ^ 3 ≤ (1 + y) ^ 2 * Real.log ((1 + y) ^ 2) := by
  have h := log_one_add_ge hy
  obtain ⟨h1, h2⟩ := abs_le.mp hy
  have ha : 0 ≤ |y| ^ 3 := by positivity
  have e4 : y ^ 4 = |y| * |y| ^ 3 := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
      _ = |y| * |y| ^ 3 := by ring
  have h4 : y ^ 4 ≤ 1 / 2 * |y| ^ 3 := by
    rw [e4]
    exact mul_le_mul_of_nonneg_right hy ha
  have h5 : (1 + y) ^ 2 ≤ 9 / 4 := by nlinarith
  have h6 : (1 + y) ^ 2 * |y| ^ 3 ≤ 9 / 4 * |y| ^ 3 := mul_le_mul_of_nonneg_right h5 ha
  have h7 : (1 + y) ^ 2 * (2 * (y - y ^ 2 / 2 - 2 * |y| ^ 3)) ≤
      (1 + y) ^ 2 * (2 * Real.log (1 + y)) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have e2 : (1 + y) ^ 2 * (2 * (y - y ^ 2 / 2 - 2 * |y| ^ 3)) =
      2 * y + 3 * y ^ 2 - y ^ 4 - 4 * ((1 + y) ^ 2 * |y| ^ 3) := by ring
  rw [Real.log_pow]
  push_cast
  linarith

/-! ### Bounded measurable functions -/

/-- Bounded measurable functions on a measurable space. -/
structure BM {X : Type*} [MeasurableSpace X] (F : X → ℝ) : Prop where
  meas : Measurable F
  bdd : ∃ C : ℝ, ∀ x, |F x| ≤ C

section BMlemmas

variable {X : Type*} [MeasurableSpace X]

theorem BM.integrable {F : X → ℝ} (hF : BM F) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable F μ := by
  obtain ⟨C, hC⟩ := hF.bdd
  exact Integrable.mono' (integrable_const C) hF.meas.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)

theorem BM.comp {F : X → ℝ} (hF : BM F) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    BM (fun x => φ (F x)) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨hφ.measurable.comp hF.meas, K, fun x => ?_⟩
  have h := hK (F x) (abs_le.mp (hC x))
  rwa [Real.norm_eq_abs] at h

theorem BM.const (c : ℝ) : BM (fun _ : X => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩

theorem BM.add {F G : X → ℝ} (hF : BM F) (hG : BM G) : BM (fun x => F x + G x) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨C', hC'⟩ := hG.bdd
  exact ⟨hF.meas.add hG.meas, C + C', fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hC' x))⟩

theorem BM.mul {F G : X → ℝ} (hF : BM F) (hG : BM G) : BM (fun x => F x * G x) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨C', hC'⟩ := hG.bdd
  refine ⟨hF.meas.mul hG.meas, C * C', fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hC' x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

theorem BM.const_mul (c : ℝ) {F : X → ℝ} (hF : BM F) : BM (fun x => c * F x) :=
  (BM.const c).mul hF

theorem BM.sq {F : X → ℝ} (hF : BM F) : BM (fun x => F x ^ 2) := hF.comp (continuous_pow 2)

theorem BM.mul_log {F : X → ℝ} (hF : BM F) : BM (fun x => F x * Real.log (F x)) :=
  hF.comp Real.continuous_mul_log

end BMlemmas

/-! ### Linearization of the entropy at the constant `1` -/

/-- The entropy of `g` under `μ`, on any measurable space. -/
noncomputable def Ent {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → ℝ) : ℝ :=
  ∫ x, g x * Real.log (g x) ∂μ - (∫ x, g x ∂μ) * Real.log (∫ x, g x ∂μ)

theorem ent_eq_Ent (μ : Measure (Point d)) (g : Point d → ℝ) : ent μ g = Ent μ g := rfl

section Linearization

variable {X : Type*} [MeasurableSpace X]

/-- A lower bound for `Ent((1 + ε h)²)` when `h` is bounded with mean zero. -/
theorem ent_lin_ge {μ : Measure X} [IsProbabilityMeasure μ] {h : X → ℝ} (hh : BM h) {C : ℝ}
    (hC : ∀ x, |h x| ≤ C) (hmean : ∫ x, h x ∂μ = 0) {ε : ℝ} (hε : 0 < ε) (hεC : ε * C ≤ 1 / 2) :
    2 * ε ^ 2 * (∫ x, h x ^ 2 ∂μ) - 10 * ε ^ 3 * C ^ 3 - ε ^ 4 * (∫ x, h x ^ 2 ∂μ) ^ 2 ≤
      Ent μ (fun x => (1 + ε * h x) ^ 2) := by
  have hy : ∀ x, |ε * h x| ≤ 1 / 2 := fun x => by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (hC x) hε.le).trans hεC
  have hF : BM (fun x => (1 + ε * h x) ^ 2) := ((BM.const 1).add (hh.const_mul ε)).sq
  have h2 : BM (fun x => h x ^ 2) := hh.sq
  have h3 : BM (fun x => |h x| ^ 3) := hh.comp ((continuous_abs).pow 3)
  -- the integral of `F log F`
  have i1 : Integrable (fun x => 2 * (ε * h x)) μ := ((hh.const_mul ε).const_mul 2).integrable μ
  have i2 : Integrable (fun x => 3 * (ε * h x) ^ 2) μ :=
    (((hh.const_mul ε).sq).const_mul 3).integrable μ
  have i3 : Integrable (fun x => 10 * |ε * h x| ^ 3) μ :=
    (((hh.const_mul ε).comp ((continuous_abs).pow 3)).const_mul 10).integrable μ
  have i12 : Integrable (fun x => 2 * (ε * h x) + 3 * (ε * h x) ^ 2) μ := i1.add i2
  have i123 : Integrable (fun x => 2 * (ε * h x) + 3 * (ε * h x) ^ 2 - 10 * |ε * h x| ^ 3) μ :=
    i12.sub i3
  have a1 : ∫ x, (2 * (ε * h x) + 3 * (ε * h x) ^ 2 - 10 * |ε * h x| ^ 3) ∂μ ≤
      ∫ x, (1 + ε * h x) ^ 2 * Real.log ((1 + ε * h x) ^ 2) ∂μ :=
    integral_mono i123 (hF.mul_log.integrable μ) fun x => sq_mul_log_ge (hy x)
  have e1 : ∫ x, 2 * (ε * h x) ∂μ = 0 := by
    have e : (fun x => 2 * (ε * h x)) = fun x => (2 * ε) * h x := by funext x; ring
    rw [e, integral_const_mul, hmean, mul_zero]
  have e2 : ∫ x, 3 * (ε * h x) ^ 2 ∂μ = 3 * ε ^ 2 * ∫ x, h x ^ 2 ∂μ := by
    have e : (fun x => 3 * (ε * h x) ^ 2) = fun x => (3 * ε ^ 2) * h x ^ 2 := by funext x; ring
    rw [e, integral_const_mul]
  have e3 : ∫ x, 10 * |ε * h x| ^ 3 ∂μ ≤ 10 * ε ^ 3 * C ^ 3 := by
    have hle : ∀ x, 10 * |ε * h x| ^ 3 ≤ 10 * ε ^ 3 * C ^ 3 := fun x => by
      rw [abs_mul, abs_of_pos hε, mul_pow]
      have := pow_le_pow_left₀ (abs_nonneg (h x)) (hC x) 3
      have hε3 : 0 ≤ ε ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this hε3]
    calc ∫ x, 10 * |ε * h x| ^ 3 ∂μ ≤ ∫ _, 10 * ε ^ 3 * C ^ 3 ∂μ :=
          integral_mono i3 (integrable_const _) hle
      _ = 10 * ε ^ 3 * C ^ 3 := by simp
  rw [integral_sub i12 i3, integral_add i1 i2, e1, e2] at a1
  -- the integral of `F`
  have e4 : ∫ x, (1 + ε * h x) ^ 2 ∂μ = 1 + ε ^ 2 * ∫ x, h x ^ 2 ∂μ := by
    have e : (fun x => (1 + ε * h x) ^ 2) = fun x => 1 + (2 * ε) * h x + ε ^ 2 * h x ^ 2 := by
      funext x; ring
    have j1 : Integrable (fun x => (2 * ε) * h x) μ := (hh.const_mul (2 * ε)).integrable μ
    have j2 : Integrable (fun x => ε ^ 2 * h x ^ 2) μ := (h2.const_mul (ε ^ 2)).integrable μ
    have j01 : Integrable (fun x => 1 + (2 * ε) * h x) μ := (integrable_const 1).add j1
    rw [e, integral_add j01 j2, integral_add (integrable_const 1) j1, integral_const_mul,
      integral_const_mul, hmean]
    simp
  have hm : 0 ≤ ∫ x, h x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hδ : 0 ≤ ε ^ 2 * ∫ x, h x ^ 2 ∂μ := mul_nonneg (sq_nonneg _) hm
  have e5 : (1 + ε ^ 2 * ∫ x, h x ^ 2 ∂μ) * Real.log (1 + ε ^ 2 * ∫ x, h x ^ 2 ∂μ) ≤
      (1 + ε ^ 2 * ∫ x, h x ^ 2 ∂μ) * (ε ^ 2 * ∫ x, h x ^ 2 ∂μ) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ε ^ 2 * ∫ x, h x ^ 2 ∂μ)
    linarith
  unfold Ent
  rw [e4]
  nlinarith

/-- Linearization: if `Ent((1 + ε h)²) ≤ ε² A` for all small `ε`, then `2 ∫ h² ≤ A`. -/
theorem two_mul_integral_sq_le {μ : Measure X} [IsProbabilityMeasure μ] {h : X → ℝ} (hh : BM h)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |h x| ≤ C) (hmean : ∫ x, h x ∂μ = 0) {A : ℝ}
    (hA : ∀ ε : ℝ, 0 < ε → ε * C ≤ 1 / 2 → Ent μ (fun x => (1 + ε * h x) ^ 2) ≤ ε ^ 2 * A) :
    2 * ∫ x, h x ^ 2 ∂μ ≤ A := by
  have hm : 0 ≤ ∫ x, h x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  set m := ∫ x, h x ^ 2 ∂μ with hmdef
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hK : 0 < 10 * C ^ 3 + m ^ 2 + 1 := by positivity
  set ε := min 1 (min (1 / (2 * (C + 1))) (η / (10 * C ^ 3 + m ^ 2 + 1))) with hεdef
  have hε0 : 0 < ε := by
    rw [hεdef]
    refine lt_min one_pos (lt_min (by positivity) (by positivity))
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ 1 / (2 * (C + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ η / (10 * C ^ 3 + m ^ 2 + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hεC : ε * C ≤ 1 / 2 := by
    have h1 : ε * C ≤ 1 / (2 * (C + 1)) * C := mul_le_mul_of_nonneg_right hε2 hC0
    have h2 : 1 / (2 * (C + 1)) * C ≤ 1 / 2 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    exact h1.trans h2
  have h1 := hA ε hε0 hεC
  have h2 := ent_lin_ge hh hC hmean hε0 hεC
  rw [← hmdef] at h2
  have h3 : ε * (10 * C ^ 3 + m ^ 2 + 1) ≤ η := by
    rw [le_div_iff₀ hK] at hε3
    exact hε3
  have hε2pos : 0 < ε ^ 2 := by positivity
  -- divide by ε²
  have h4 : ε ^ 2 * (2 * m) ≤ ε ^ 2 * (A + η) := by
    have hC3 : 0 ≤ C ^ 3 := by positivity
    have hm2 : 0 ≤ m ^ 2 := sq_nonneg _
    have h5 : 10 * ε ^ 3 * C ^ 3 + ε ^ 4 * m ^ 2 ≤ ε ^ 2 * η := by
      have h6 : ε ^ 4 * m ^ 2 ≤ ε ^ 3 * m ^ 2 := by
        have : ε ^ 4 ≤ ε ^ 3 := by
          have e : ε ^ 4 = ε ^ 3 * ε := by ring
          rw [e]
          exact mul_le_of_le_one_right (by positivity) hε1
        exact mul_le_mul_of_nonneg_right this hm2
      have h7 : ε ^ 2 * (ε * (10 * C ^ 3 + m ^ 2 + 1)) ≤ ε ^ 2 * η :=
        mul_le_mul_of_nonneg_left h3 hε2pos.le
      have h8 : 0 ≤ ε ^ 3 := by positivity
      nlinarith
    nlinarith
  exact le_of_mul_le_mul_left h4 hε2pos

end Linearization

/-! ### The function `Ψ` and the variational formula for the entropy -/

section Entropy

variable {X : Type*} [MeasurableSpace X]

theorem BM.sub {F G : X → ℝ} (hF : BM F) (hG : BM G) : BM (fun x => F x - G x) := by
  have h := hF.add (hG.const_mul (-1))
  have e : (fun x => F x + -1 * G x) = fun x => F x - G x := by
    funext x
    ring
  rwa [e] at h

/-- `Ψ_s(y) = y log y − y log s − y + s`. -/
noncomputable def Psi (s y : ℝ) : ℝ := y * Real.log y - y * Real.log s - y + s

theorem Psi_nonneg {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) : 0 ≤ Psi s y := by
  unfold Psi
  rcases hy.eq_or_lt with h | h
  · rw [← h]
    simp only [zero_mul, sub_zero, zero_add]
    exact hs.le
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hs h)
    rw [Real.log_div hs.ne' h.ne'] at h1
    have h2 : y * (Real.log s - Real.log y) ≤ y * (s / y - 1) :=
      mul_le_mul_of_nonneg_left h1 h.le
    have h3 : y * (s / y - 1) = s - y := by field_simp
    have h4 : y * (Real.log s - Real.log y) = y * Real.log s - y * Real.log y := by ring
    linarith

theorem continuous_Psi (s : ℝ) : Continuous (Psi s) := by
  unfold Psi
  exact ((Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).sub
    continuous_id).add continuous_const

theorem integral_Psi {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ} (hg : BM g) (s : ℝ) :
    ∫ x, Psi s (g x) ∂μ =
      ∫ x, g x * Real.log (g x) ∂μ - (∫ x, g x ∂μ) * Real.log s - ∫ x, g x ∂μ + s := by
  have i1 := hg.mul_log.integrable μ
  have i2 : Integrable (fun x => g x * Real.log s) μ := (hg.integrable μ).mul_const _
  have i3 := hg.integrable μ
  have i12 : Integrable (fun x => g x * Real.log (g x) - g x * Real.log s) μ := i1.sub i2
  have i123 : Integrable (fun x => g x * Real.log (g x) - g x * Real.log s - g x) μ :=
    i12.sub i3
  unfold Psi
  rw [integral_add i123 (integrable_const s), integral_sub i12 i3, integral_sub i1 i2,
    integral_mul_const, integral_const, probReal_univ, one_smul]

theorem Ent_le_integral_Psi {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ} (hg : BM g)
    (hg0 : ∀ x, 0 ≤ g x) {s : ℝ} (hs : 0 < s) : Ent μ g ≤ ∫ x, Psi s (g x) ∂μ := by
  rw [integral_Psi hg s]
  have hm : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg0
  have h := Psi_nonneg hs hm
  unfold Psi at h
  unfold Ent
  linarith

theorem Ent_eq_integral_Psi {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ} (hg : BM g) :
    Ent μ g = ∫ x, Psi (∫ x, g x ∂μ) (g x) ∂μ := by
  rw [integral_Psi hg]
  unfold Ent
  ring

/-! ### Adding a constant inside the entropy -/

theorem mul_log_add_le {y ε : ℝ} (hy : 0 ≤ y) (hε : 0 < ε) :
    y * Real.log y + ε * Real.log ε ≤ (y + ε) * Real.log (y + ε) := by
  have h2 : ε * Real.log ε ≤ ε * Real.log (y + ε) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log hε (by linarith)) hε.le
  have e : (y + ε) * Real.log (y + ε) = y * Real.log (y + ε) + ε * Real.log (y + ε) := by ring
  rcases hy.eq_or_lt with h | h
  · rw [← h]
    simp
  · have h1 : y * Real.log y ≤ y * Real.log (y + ε) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log h (by linarith)) h.le
    rw [e]
    linarith

theorem shift_aux {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε) :
    (m + ε) * Real.log (m + ε) - m * Real.log m - ε * Real.log ε ≤
      ε + ε * Real.log ((m + ε) / ε) := by
  rw [Real.log_div (by linarith) hε.ne']
  have e : (m + ε) * Real.log (m + ε) - m * Real.log m - ε * Real.log ε =
      m * (Real.log (m + ε) - Real.log m) + ε * (Real.log (m + ε) - Real.log ε) := by ring
  rw [e]
  rcases hm.eq_or_lt with h | h
  · rw [← h]
    simp only [zero_mul, zero_add]
    linarith
  · have h3 : Real.log (m + ε) - Real.log m ≤ ε / m := by
      have h5 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < m + ε) h)
      rw [Real.log_div (by linarith) h.ne'] at h5
      have e2 : (m + ε) / m - 1 = ε / m := by field_simp; ring
      linarith
    have h4 : m * (Real.log (m + ε) - Real.log m) ≤ ε := by
      calc m * (Real.log (m + ε) - Real.log m) ≤ m * (ε / m) :=
            mul_le_mul_of_nonneg_left h3 h.le
        _ = ε := by field_simp
    linarith

/-- `Ent(g) ≤ Ent(g + ε) + ε + ε log((m + ε)/ε)`, with `m` the mean of `g`. -/
theorem Ent_le_Ent_add {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ} (hg : BM g)
    (hg0 : ∀ x, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) :
    Ent μ g ≤ Ent μ (fun x => g x + ε) + ε + ε * Real.log ((∫ x, g x ∂μ + ε) / ε) := by
  have hgε : BM (fun x => g x + ε) := hg.add (BM.const ε)
  have i1 := hg.mul_log.integrable μ
  have i2 := hgε.mul_log.integrable μ
  have hm : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg0
  have i3 : Integrable (fun x => g x * Real.log (g x) + ε * Real.log ε) μ :=
    i1.add (integrable_const _)
  have h1 : ∫ x, g x * Real.log (g x) ∂μ + ε * Real.log ε ≤
      ∫ x, (g x + ε) * Real.log (g x + ε) ∂μ := by
    have h := integral_mono i3 i2 (fun x => mul_log_add_le (hg0 x) hε)
    rwa [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul] at h
  have e1 : ∫ x, (g x + ε) ∂μ = ∫ x, g x ∂μ + ε := by
    rw [integral_add (hg.integrable μ) (integrable_const ε), integral_const, probReal_univ,
      one_smul]
  have h2 := shift_aux hm hε
  unfold Ent
  rw [e1]
  linarith

/-! ### The Cauchy–Schwarz inequality and the core estimate of the two-scale argument -/

end Entropy

end

section

variable {d : ℕ}

/-! ### Gradients -/

theorem continuous_gradient {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) := by
  have e : gradient f = fun x => (InnerProductSpace.toDual ℝ (Point d)).symm (fderiv ℝ f x) := rfl
  rw [e]
  exact (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

theorem fderiv_eq_inner_gradient (f : Point d → ℝ) (x v : Point d) :
    fderiv ℝ f x v = ⟪gradient f x, v⟫ := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

/-! ### The Gaussian base measure -/

theorem integrable_exp_neg_sq (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Point d => Real.exp (-b * ‖x‖ ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  positivity

theorem exp_neg_baseB (d : ℕ) :
    (fun x : Point d => Real.exp (-baseB d x)) = fun x => Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) := by
  funext x
  unfold baseB
  rw [neg_mul]

theorem partition_baseB (d : ℕ) :
    partition (baseB d) =
      ENNReal.ofReal ((Real.pi / (3 / 4)) ^ ((Module.finrank ℝ (Point d) : ℝ) / 2)) := by
  have hI : Integrable (fun x : Point d => Real.exp (-baseB d x)) := by
    rw [exp_neg_baseB]
    exact integrable_exp_neg_sq d (by norm_num)
  have h : ENNReal.ofReal (∫ x : Point d, Real.exp (-baseB d x)) = partition (baseB d) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    rfl
  rw [← h, exp_neg_baseB, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]

theorem gamma0_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (gamma0 d) := by
  have hpos : (0 : ℝ) < (Real.pi / (3 / 4)) ^ ((Module.finrank ℝ (Point d) : ℝ) / 2) := by
    positivity
  have h0 : partition (baseB d) ≠ 0 := by
    rw [partition_baseB]
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have htop : partition (baseB d) ≠ ⊤ := by
    rw [partition_baseB]
    exact ENNReal.ofReal_ne_top
  constructor
  unfold gamma0 gibbs
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

theorem integral_gamma0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Point d → E) :
    ∫ x, F x ∂(gamma0 d) = ((partition (baseB d))⁻¹).toReal •
      ∫ x : Point d, Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • F x := by
  have hmeas : Measurable (gibbsDensity (baseB d)) := by
    unfold gibbsDensity baseB
    fun_prop
  unfold gamma0 gibbs
  rw [integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (ENNReal.ofReal (Real.exp (-baseB d x))).toReal • F x = _
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  unfold baseB
  simp only [neg_mul]

theorem charFun_gamma0_aux (t : Point d) :
    ∫ x : Point d, Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • Complex.exp (⟪x, t⟫ * Complex.I) =
      (Real.pi / (3 / 4 : ℂ)) ^ (Module.finrank ℝ (Point d) / 2 : ℂ) *
        Complex.exp (-(‖t‖ ^ 2 / 3 : ℝ)) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Point d) (b := (3 / 4 : ℂ))
    (by norm_num) Complex.I t
  have e1 : (fun x : Point d =>
      Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • Complex.exp (⟪x, t⟫ * Complex.I)) =
      fun v : Point d => Complex.exp (-(3 / 4 : ℂ) * ‖v‖ ^ 2 + Complex.I * ⟪t, v⟫) := by
    funext x
    rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm]
    congr 1
    push_cast
    ring
  rw [e1, h]
  congr 2
  rw [Complex.I_sq]
  push_cast
  ring

theorem charFun_gamma0 (t : Point d) :
    charFun (gamma0 d) t = Complex.exp (-(‖t‖ ^ 2 / 3 : ℝ)) := by
  have hP := gamma0_isProbabilityMeasure d
  have key : ∀ s : Point d, charFun (gamma0 d) s =
      (((partition (baseB d))⁻¹).toReal : ℂ) *
        (Real.pi / (3 / 4 : ℂ)) ^ (Module.finrank ℝ (Point d) / 2 : ℂ) *
        Complex.exp (-(‖s‖ ^ 2 / 3 : ℝ)) := by
    intro s
    rw [charFun_apply, integral_gamma0, charFun_gamma0_aux, Complex.real_smul, mul_assoc]
  have h0 := key 0
  rw [charFun_zero, probReal_univ] at h0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    neg_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, Complex.ofReal_one] at h0
  rw [key t, ← h0, one_mul]

/-- `γ₀ = N(0, (2/3) I)` is the image of the standard Gaussian under `x ↦ √(2/3) x`. -/
theorem gamma0_eq_map_stdGaussian (d : ℕ) :
    gamma0 d = (stdGaussian (Point d)).map (fun x : Point d => Real.sqrt (2 / 3) • x) := by
  have hP := gamma0_isProbabilityMeasure d
  have hP2 : IsProbabilityMeasure
      ((stdGaussian (Point d)).map (fun x : Point d => Real.sqrt (2 / 3) • x)) :=
    Measure.isProbabilityMeasure_map (measurable_const_smul _).aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hn : ‖Real.sqrt (2 / 3) • t‖ ^ 2 = 2 / 3 * ‖t‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by norm_num)]
  rw [charFun_gamma0, charFun_map_smul, charFun_stdGaussian]
  congr 1
  rw [← Complex.ofReal_pow, hn]
  push_cast
  ring

/-! ### The Gaussian log-Sobolev inequality for `γ₀` -/

/-- The linear map `y ↦ √(2/3) y` from `ℝ^d` with the product structure to Euclidean space. -/
noncomputable def embed (d : ℕ) : (Fin d → ℝ) →L[ℝ] Point d :=
  Real.sqrt (2 / 3) • ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] Point d)

theorem gamma0_eq_map_pi (d : ℕ) :
    gamma0 d = (GaussianMeasure.stdGaussianPi d).map (embed d) := by
  have h : (embed d : (Fin d → ℝ) → Point d) =
      (fun x : Point d => Real.sqrt (2 / 3) • x) ∘ (WithLp.toLp 2) := rfl
  have h2 : stdGaussian (Point d) =
      (GaussianMeasure.stdGaussianPi d).map (WithLp.toLp 2) := map_pi_eq_stdGaussian.symm
  rw [gamma0_eq_map_stdGaussian, h2, Measure.map_map (measurable_const_smul _) (by fun_prop), h]

theorem partialDeriv_comp_embed {f : Point d → ℝ} (hf : Differentiable ℝ f) (i : Fin d)
    (y : Fin d → ℝ) :
    GaussianLSI.partialDeriv i (fun y => f (embed d y)) y =
      Real.sqrt (2 / 3) * (gradient f (embed d y)) i := by
  unfold GaussianLSI.partialDeriv
  have h : fderiv ℝ (fun y => f (embed d y)) y = (fderiv ℝ f (embed d y)).comp (embed d) :=
    ((hf (embed d y)).hasFDerivAt.comp y (embed d).hasFDerivAt).fderiv
  have e : embed d (Pi.single i (1 : ℝ)) =
      Real.sqrt (2 / 3) • EuclideanSpace.single i (1 : ℝ) := rfl
  rw [h, ContinuousLinearMap.comp_apply, fderiv_eq_inner_gradient, e, real_inner_smul_right,
    EuclideanSpace.inner_single_right]
  simp

theorem gradNormSq_comp_embed {f : Point d → ℝ} (hf : Differentiable ℝ f) (y : Fin d → ℝ) :
    GaussianLSI.gradNormSq d (fun y => f (embed d y)) y =
      2 / 3 * ‖gradient f (embed d y)‖ ^ 2 := by
  unfold GaussianLSI.gradNormSq
  simp_rw [partialDeriv_comp_embed hf, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 / 3 by norm_num)]
  rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]

/-- The Gaussian log-Sobolev inequality `LSI(3/2)` for `γ₀ = N(0, (2/3) I)`, for `C¹` functions
that are bounded together with their gradient. -/
theorem gaussian_lsi {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {G : ℝ} (hG : ∀ x, ‖gradient f x‖ ≤ G) :
    ent (gamma0 d) (fun x => f x ^ 2) ≤ 4 / 3 * energy (gamma0 d) f := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hfc : Continuous f := hf.continuous
  have hg1 : ContDiff ℝ 1 (fun y : Fin d → ℝ => f (embed d y)) := hf.comp (embed d).contDiff
  have hgc : Continuous (fun y : Fin d → ℝ => f (embed d y)) := hg1.continuous
  have hcont : ∀ i : Fin d, Continuous
      (fun y => GaussianLSI.partialDeriv i (fun y => f (embed d y)) y) := fun i =>
    (hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hmem : GaussianLSI.MemW12GaussianPi d (fun y => f (embed d y))
      (GaussianMeasure.stdGaussianPi d) := by
    refine ⟨MemLp.of_bound hgc.aestronglyMeasurable C (ae_of_all _ fun y => ?_), fun i => ?_⟩
    · rw [Real.norm_eq_abs]
      exact hC _
    · refine MemLp.of_bound (hcont i).aestronglyMeasurable G (ae_of_all _ fun y => ?_)
      rw [partialDeriv_comp_embed hdiff, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : Real.sqrt (2 / 3) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
      have h2 : |(gradient f (embed d y)) i| ≤ ‖gradient f (embed d y)‖ := by
        have h3 := PiLp.norm_apply_le (gradient f (embed d y)) i
        rwa [Real.norm_eq_abs] at h3
      calc Real.sqrt (2 / 3) * |(gradient f (embed d y)) i| ≤ 1 * G :=
            mul_le_mul h1 (h2.trans (hG _)) (abs_nonneg _) zero_le_one
        _ = G := one_mul G
  have hφ : Continuous (fun u : ℝ => u ^ 2 * Real.log (u ^ 2)) :=
    Real.continuous_mul_log.comp (continuous_pow 2)
  have hlog : Integrable (fun y => (f (embed d y)) ^ 2 * Real.log ((f (embed d y)) ^ 2))
      (GaussianMeasure.stdGaussianPi d) := by
    obtain ⟨K, hK⟩ :=
      (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hφ.continuousOn
    exact Integrable.mono' (integrable_const K) (hφ.comp hgc).aestronglyMeasurable
      (ae_of_all _ fun y => hK (f (embed d y)) (abs_le.mp (hC _)))
  have key := GaussianLSI.gaussian_logSobolev_W12_pi hmem (hdiff.comp (embed d).differentiable)
    hcont hlog
  have key' : (∫ y, (f (embed d y)) ^ 2 * Real.log ((f (embed d y)) ^ 2)
        ∂(GaussianMeasure.stdGaussianPi d)) -
      (∫ y, (f (embed d y)) ^ 2 ∂(GaussianMeasure.stdGaussianPi d)) *
        Real.log (∫ y, (f (embed d y)) ^ 2 ∂(GaussianMeasure.stdGaussianPi d)) ≤
      2 * ∫ y, GaussianLSI.gradNormSq d (fun y => f (embed d y)) y
        ∂(GaussianMeasure.stdGaussianPi d) := key
  simp_rw [gradNormSq_comp_embed hdiff] at key'
  rw [integral_const_mul] at key'
  have hmeas : AEMeasurable (embed d) (GaussianMeasure.stdGaussianPi d) :=
    (embed d).continuous.measurable.aemeasurable
  have i1 : ∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂(gamma0 d) =
      ∫ y, (f (embed d y)) ^ 2 * Real.log ((f (embed d y)) ^ 2)
        ∂(GaussianMeasure.stdGaussianPi d) := by
    rw [gamma0_eq_map_pi, integral_map hmeas (f := fun x => f x ^ 2 * Real.log (f x ^ 2))
      (hφ.comp hfc).aestronglyMeasurable]
  have i2 : ∫ x, f x ^ 2 ∂(gamma0 d) =
      ∫ y, (f (embed d y)) ^ 2 ∂(GaussianMeasure.stdGaussianPi d) := by
    rw [gamma0_eq_map_pi, integral_map hmeas (f := fun x => f x ^ 2)
      (hfc.pow 2).aestronglyMeasurable]
  have i3 : ∫ x, ‖gradient f x‖ ^ 2 ∂(gamma0 d) =
      ∫ y, ‖gradient f (embed d y)‖ ^ 2 ∂(GaussianMeasure.stdGaussianPi d) := by
    rw [gamma0_eq_map_pi, integral_map hmeas (f := fun x => ‖gradient f x‖ ^ 2)
      ((continuous_gradient hf).norm.pow 2).aestronglyMeasurable]
  unfold ent energy
  rw [i1, i2, i3]
  linarith

end

section

variable {d : ℕ}

/-! ### Polar coordinates -/

/-- The unit sphere of `ℝ^d`. -/
abbrev Sph (d : ℕ) : Type := Metric.sphere (0 : Point d) 1

theorem nontrivial_point (hd : 1 ≤ d) : Nontrivial (Point d) := by
  refine ⟨⟨EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ), 0, fun h => ?_⟩⟩
  have h1 : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (1 : ℝ)‖ = 1 := by simp
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem sphereUnif_isProbabilityMeasure (hd : 1 ≤ d) : IsProbabilityMeasure (sphereUnif d) := by
  have hnt : Nontrivial (Point d) := nontrivial_point hd
  unfold sphereUnif
  exact cond_isProbabilityMeasure (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))

theorem norm_smul_sphere {r : ℝ} (hr : 0 ≤ r) (θ : Sph d) : ‖r • (θ : Point d)‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, norm_eq_of_mem_sphere θ, mul_one]

/-- Integration in polar coordinates. -/
theorem integral_polar (hd : 1 ≤ d) {G : Point d → ℝ} (hG : Integrable G) :
    ∫ x, G x = ∫ r : Set.Ioi (0 : ℝ), (∫ θ : Sph d, G ((r : ℝ) • (θ : Point d))
      ∂(volume : Measure (Point d)).toSphere)
      ∂(Measure.volumeIoiPow (Module.finrank ℝ (Point d) - 1)) := by
  have hnt : Nontrivial (Point d) := nontrivial_point hd
  have h0 : (volume : Measure (Point d)) ({0} : Set (Point d)) = 0 := measure_singleton 0
  have hms : MeasurableSet ({0}ᶜ : Set (Point d)) := (measurableSet_singleton 0).compl
  have hae : ∀ᵐ x ∂(volume : Measure (Point d)), x ∈ ({0}ᶜ : Set (Point d)) :=
    compl_mem_ae_iff.mpr h0
  have h1 : ∫ x, G x = ∫ x in ({0}ᶜ : Set (Point d)), G x := by
    rw [Measure.restrict_eq_self_of_ae_mem hae]
  have h2 : ∫ x in ({0}ᶜ : Set (Point d)), G x =
      ∫ x : ({0}ᶜ : Set (Point d)), G (x : Point d)
        ∂((volume : Measure (Point d)).comap (↑)) := (integral_subtype_comap hms G).symm
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (Point d))
  have hemb := (homeomorphUnitSphereProd (Point d)).measurableEmbedding
  have hcomp : ∀ x : ({0}ᶜ : Set (Point d)),
      G (((homeomorphUnitSphereProd (Point d) x).2 : ℝ) •
        ((homeomorphUnitSphereProd (Point d) x).1 : Point d)) = G (x : Point d) := by
    intro x
    rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr x.2)]
  have h3 : ∫ x : ({0}ᶜ : Set (Point d)), G (x : Point d)
        ∂((volume : Measure (Point d)).comap (↑)) =
      ∫ p : Sph d × Set.Ioi (0 : ℝ), G ((p.2 : ℝ) • (p.1 : Point d))
        ∂((volume : Measure (Point d)).toSphere.prod
          (Measure.volumeIoiPow (Module.finrank ℝ (Point d) - 1))) := by
    rw [← hmp.integral_comp hemb
      (fun p : Sph d × Set.Ioi (0 : ℝ) => G ((p.2 : ℝ) • (p.1 : Point d)))]
    exact integral_congr_ae (ae_of_all _ fun x => (hcomp x).symm)
  have hint : Integrable (fun p : Sph d × Set.Ioi (0 : ℝ) => G ((p.2 : ℝ) • (p.1 : Point d)))
      ((volume : Measure (Point d)).toSphere.prod
        (Measure.volumeIoiPow (Module.finrank ℝ (Point d) - 1))) := by
    rw [← hmp.integrable_comp_emb hemb]
    have e : ((fun p : Sph d × Set.Ioi (0 : ℝ) => G ((p.2 : ℝ) • (p.1 : Point d))) ∘
        homeomorphUnitSphereProd (Point d)) = G ∘ ((↑) : ({0}ᶜ : Set (Point d)) → Point d) :=
      funext hcomp
    rw [e]
    exact (integrableOn_iff_comap_subtypeVal hms).mp hG.integrableOn
  rw [h1, h2, h3, integral_prod_symm _ hint]

/-- The spherical mean `r ↦ ∫ F(r θ) ω(dθ)`. -/
noncomputable def sphMean (F : Point d → ℝ) (r : ℝ) : ℝ :=
  ∫ θ : Sph d, F (r • (θ : Point d)) ∂(sphereUnif d)

theorem integral_sphereUnif (g : Sph d → ℝ) :
    ∫ θ, g θ ∂(sphereUnif d) =
      (((volume : Measure (Point d)).toSphere Set.univ)⁻¹).toReal *
        ∫ θ, g θ ∂(volume : Measure (Point d)).toSphere := by
  unfold sphereUnif
  rw [ProbabilityTheory.cond, integral_smul_measure, Measure.restrict_univ, smul_eq_mul]

theorem measurable_smul_sphere :
    Measurable (fun p : ℝ × Sph d => p.1 • (p.2 : Point d)) :=
  (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).measurable

theorem measurable_sphMean (hd : 1 ≤ d) {F : Point d → ℝ} (hF : Measurable F) :
    Measurable (sphMean F) := by
  have := sphereUnif_isProbabilityMeasure hd
  have h : StronglyMeasurable (Function.uncurry fun (r : ℝ) (θ : Sph d) => F (r • (θ : Point d))) :=
    (hF.comp measurable_smul_sphere).stronglyMeasurable
  exact h.integral_prod_right.measurable

theorem BM.sphMean (hd : 1 ≤ d) {F : Point d → ℝ} (hF : BM F) : BM (sphMean F) := by
  have := sphereUnif_isProbabilityMeasure hd
  obtain ⟨C, hC⟩ := hF.bdd
  refine ⟨measurable_sphMean hd hF.meas, C, fun r => ?_⟩
  unfold AngularLSI.sphMean
  have h := norm_integral_le_of_norm_le_const (μ := sphereUnif d)
    (f := fun θ : Sph d => F (r • (θ : Point d))) (C := C)
    (ae_of_all _ fun θ => by rw [Real.norm_eq_abs]; exact hC _)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

theorem BM.comp_measurable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {F : Y → ℝ}
    (hF : BM F) {φ : X → Y} (hφ : Measurable φ) : BM (fun x => F (φ x)) := by
  obtain ⟨C, hC⟩ := hF.bdd
  exact ⟨hF.meas.comp hφ, C, fun x => hC _⟩

/-- Averaging over the directions does not change a Gaussian integral. -/
theorem integral_gamma0_polar (hd : 1 ≤ d) {F : Point d → ℝ} (hF : BM F) :
    ∫ x, F x ∂(gamma0 d) = ∫ x, sphMean F ‖x‖ ∂(gamma0 d) := by
  have hnt : Nontrivial (Point d) := nontrivial_point hd
  have hΦ : BM (fun x : Point d => sphMean F ‖x‖) := (hF.sphMean hd).comp_measurable measurable_norm
  have hw := integrable_exp_neg_sq d (show (0 : ℝ) < 3 / 4 by norm_num)
  have hint : ∀ {H : Point d → ℝ}, BM H →
      Integrable (fun x : Point d => Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) * H x) := by
    intro H hH
    obtain ⟨C, hC⟩ := hH.bdd
    refine (hw.mul_const C).mono' ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_norm.pow 2))).measurable.mul hH.meas).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hC x) (Real.exp_pos _).le
  rw [integral_gamma0, integral_gamma0]
  congr 1
  simp only [smul_eq_mul]
  rw [integral_polar hd (hint hF), integral_polar hd (hint hΦ)]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  have hr : (0 : ℝ) < r := r.2
  have hfin : ((volume : Measure (Point d)).toSphere Set.univ) ≠ ⊤ := measure_ne_top _ _
  have hne : ((volume : Measure (Point d)).toSphere Set.univ) ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  have hpos : ((volume : Measure (Point d)).toSphere Set.univ).toReal ≠ 0 :=
    (ENNReal.toReal_pos hne hfin).ne'
  simp only [norm_smul_sphere hr.le]
  rw [integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
  unfold sphMean
  rw [integral_sphereUnif, ENNReal.toReal_inv, Measure.real]
  field_simp

theorem gamma0_ae_ne_zero (hd : 1 ≤ d) : ∀ᵐ x ∂(gamma0 d), x ≠ 0 := by
  have hnt : Nontrivial (Point d) := nontrivial_point hd
  have hvol : (volume : Measure (Point d)) {0} = 0 := measure_singleton 0
  have hz : gamma0 d ({0} : Set (Point d)) = 0 := by
    unfold gamma0 gibbs
    rw [Measure.smul_apply, smul_eq_mul, withDensity_apply _ (measurableSet_singleton 0),
      setLIntegral_measure_zero _ _ hvol, mul_zero]
  exact compl_mem_ae_iff.mpr hz

/-- If the spherical means of `F` over spheres of positive radius are all equal to `c`, then
the Gaussian integral of `F` is `c`. -/
theorem integral_gamma0_of_sphMean_const (hd : 1 ≤ d) {F : Point d → ℝ} (hF : BM F) {c : ℝ}
    (h : ∀ r : ℝ, 0 < r → sphMean F r = c) : ∫ x, F x ∂(gamma0 d) = c := by
  have := gamma0_isProbabilityMeasure d
  rw [integral_gamma0_polar hd hF]
  have h1 : (fun x : Point d => sphMean F ‖x‖) =ᵐ[gamma0 d] fun _ => c := by
    filter_upwards [gamma0_ae_ne_zero hd] with x hx
    exact h _ (norm_pos_iff.mpr hx)
  rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]

end

section

/-! ### The latitude -/

theorem lat_eq (d : ℕ) (u x : Point d) : lat d u x = Real.sqrt d * (⟪u, x⟫ / ‖x‖) := by
  unfold lat
  split_ifs with h
  · simp [h]
  · rw [mul_div_assoc]

theorem measurable_lat (d : ℕ) (u : Point d) : Measurable (lat d u) := by
  have h : lat d u = fun x => Real.sqrt d * (⟪u, x⟫ / ‖x‖) := funext (lat_eq d u)
  rw [h]
  exact measurable_const.mul ((measurable_const.inner measurable_id).div measurable_norm)

theorem measurable_latDensity (d : ℕ) : Measurable (latDensity d) := by
  unfold latDensity
  exact Measurable.ite (measurableSet_lt measurable_abs measurable_const)
    (measurable_const.mul ((measurable_const.sub
      ((measurable_id.pow_const 2).div_const _)).pow_const _)) measurable_const

theorem latDensity_nonneg {d : ℕ} (hd : 2 ≤ d) (s : ℝ) : 0 ≤ latDensity d s := by
  unfold latDensity
  split_ifs with h
  · have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h2 : 0 < Real.Gamma (((d : ℝ) - 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : s ^ 2 < (d : ℝ) := by
      have := (Real.lt_sqrt (abs_nonneg s)).mp h
      rwa [sq_abs] at this
    have h4 : 0 ≤ 1 - s ^ 2 / (d : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      exact h3.le
    exact mul_nonneg (div_nonneg h1.le (mul_nonneg (Real.sqrt_nonneg _) h2.le))
      (Real.rpow_nonneg h4 _)
  · exact le_refl 0

theorem lat_smul {d : ℕ} (u x : Point d) {c : ℝ} (hc : 0 < c) : lat d u (c • x) = lat d u x := by
  unfold lat
  by_cases hx : x = 0
  · simp [hx]
  · have hcx : c • x ≠ 0 := smul_ne_zero hc.ne' hx
    rw [if_neg hcx, if_neg hx, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp

/-- Integration against the law of the latitude. -/
theorem integral_comp_lat {d : ℕ} {u : Point d}
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    (hqn : ∀ s, 0 ≤ latDensity d s) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ x, f (lat d u x) ∂gamma0 d = ∫ s, f s * latDensity d s := by
  calc ∫ x, f (lat d u x) ∂gamma0 d = ∫ s, f s ∂((gamma0 d).map (lat d u)) :=
        (integral_map (measurable_lat d u).aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ s, f s ∂(volume.withDensity (fun s => ENNReal.ofReal (latDensity d s))) := by
        rw [hmap]
    _ = ∫ s, (ENNReal.ofReal (latDensity d s)).toReal • f s :=
        integral_withDensity_eq_integral_toReal_smul (measurable_latDensity d).ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f
    _ = ∫ s, f s * latDensity d s := by
        refine integral_congr_ae (ae_of_all _ fun s => ?_)
        show (ENNReal.ofReal (latDensity d s)).toReal • f s = f s * latDensity d s
        rw [ENNReal.toReal_ofReal (hqn s), smul_eq_mul, mul_comm]

/-! ### The angular laws -/

/-- The two properties of the capped hinge that are used. -/
structure HingeOK (ϱ : ℝ → ℝ) (t : ℝ) : Prop where
  cont : Continuous (hinge ϱ t)
  range : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2

section Angular

variable (ϱ : ℝ → ℝ) (d : ℕ) (t : ℝ) (u : Point d)

/-- The hinge as a function on the unit sphere, `θ ↦ h_t(√d u·θ)`. -/
noncomputable def hS (θ : Sph d) : ℝ := hinge ϱ t (Real.sqrt d * ⟪u, (θ : Point d)⟫)

/-- The normalizer of the angular law. -/
noncomputable def angNorm (β : ℝ) : ℝ := ∫ θ, angWeight ϱ d t β u θ ∂(sphereUnif d)

variable {ϱ d t u}

theorem angWeight_eq (β : ℝ) (θ : Sph d) :
    angWeight ϱ d t β u θ = Real.exp (β * hS ϱ d t u θ) := rfl

theorem continuous_hS (h : HingeOK ϱ t) : Continuous (hS ϱ d t u) :=
  h.cont.comp (continuous_const.mul (continuous_const.inner continuous_subtype_val))

theorem continuous_angWeight (h : HingeOK ϱ t) (β : ℝ) : Continuous (angWeight ϱ d t β u) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_hS h))

theorem angWeight_pos (β : ℝ) (θ : Sph d) : 0 < angWeight ϱ d t β u θ := Real.exp_pos _

theorem angNorm_nonneg (β : ℝ) : 0 ≤ angNorm ϱ d t u β :=
  integral_nonneg fun θ => (angWeight_pos β θ).le

/-- Integration against the angular law. -/
theorem integral_angLaw (h : HingeOK ϱ t) (β : ℝ) (g : Sph d → ℝ) :
    ∫ θ, g θ ∂(angLaw ϱ d t β u) =
      (∫ θ, g θ * angWeight ϱ d t β u θ ∂(sphereUnif d)) / angNorm ϱ d t u β := by
  have hm : Measurable (fun θ : Sph d => ENNReal.ofReal
      (angWeight ϱ d t β u θ / ∫ θ', angWeight ϱ d t β u θ' ∂sphereUnif d)) :=
    ((continuous_angWeight h β).measurable.div_const _).ennreal_ofReal
  unfold angLaw
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun θ => ENNReal.ofReal_lt_top) g, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  show (ENNReal.ofReal (angWeight ϱ d t β u θ / angNorm ϱ d t u β)).toReal • g θ =
    g θ * angWeight ϱ d t β u θ / angNorm ϱ d t u β
  rw [ENNReal.toReal_ofReal (div_nonneg (angWeight_pos β θ).le (angNorm_nonneg β)), smul_eq_mul]
  ring

theorem measurable_smul_const_sphere (r : ℝ) :
    Measurable (fun θ : Sph d => r • (θ : Point d)) := by
  have h : Continuous (fun θ : Sph d => r • (θ : Point d)) :=
    continuous_subtype_val.const_smul r
  exact h.measurable

/-- Integration against the angular law carried by the sphere of radius `r`. -/
theorem integral_scaledAngLaw {F : Point d → ℝ} (hF : Measurable F) (β r : ℝ) :
    ∫ x, F x ∂(scaledAngLaw ϱ d t β r u) =
      ∫ θ : Sph d, F (r • (θ : Point d)) ∂(angLaw ϱ d t β u) := by
  unfold scaledAngLaw
  exact integral_map (measurable_smul_const_sphere r).aemeasurable hF.aestronglyMeasurable

/-- The normalizer of the angular law is the one-dimensional integral `Z_β` of Lemma 8.6. -/
theorem angNorm_eq_angZ (hd : 2 ≤ d) (h : HingeOK ϱ t)
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s))) (β : ℝ) :
    angNorm ϱ d t u β = angZ ϱ d t β := by
  have hF : BM (fun x : Point d => Real.exp (β * hinge ϱ t (lat d u x))) := by
    refine ⟨Real.measurable_exp.comp ((h.cont.measurable.comp (measurable_lat d u)).const_mul β),
      Real.exp (|β| * (4 * t ^ 2)), fun x => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    calc β * hinge ϱ t (lat d u x) ≤ |β| * hinge ϱ t (lat d u x) :=
          mul_le_mul_of_nonneg_right (le_abs_self β) (h.range _).1
      _ ≤ |β| * (4 * t ^ 2) := mul_le_mul_of_nonneg_left (h.range _).2 (abs_nonneg β)
  have h1 : ∫ x, Real.exp (β * hinge ϱ t (lat d u x)) ∂(gamma0 d) = angNorm ϱ d t u β := by
    refine integral_gamma0_of_sphMean_const (by omega) hF fun r hr => ?_
    unfold sphMean angNorm
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    show Real.exp (β * hinge ϱ t (lat d u (r • (θ : Point d)))) = angWeight ϱ d t β u θ
    rw [lat_smul u _ hr, lat_eq, norm_eq_of_mem_sphere θ, div_one]
    rfl
  have h2 := integral_comp_lat hmap (latDensity_nonneg hd)
    (f := fun s => Real.exp (β * hinge ϱ t s))
    (Real.measurable_exp.comp (h.cont.measurable.const_mul β))
  rw [← h1, h2]
  rfl

end Angular

end

/-! ### Further properties of `Ψ` -/

theorem Psi_zero (s : ℝ) : Psi s 0 = s := by simp [Psi]

theorem Psi_self (s : ℝ) : Psi s s = 0 := by unfold Psi; ring

theorem Psi_le_sq {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) : Psi s y ≤ (y - s) ^ 2 / s := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [Psi_zero]
    have e : ((0 : ℝ) - s) ^ 2 / s = s := by field_simp; ring
    rw [e]
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hs)
    rw [Real.log_div hy.ne' hs.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hy.le
    have e : (y - s) ^ 2 / s = y * (y / s - 1) - y + s := by field_simp; ring
    rw [e]
    unfold Psi
    linarith

theorem Psi_le_self {s y : ℝ} (hy : 0 ≤ y) (hys : y ≤ s) : Psi s y ≤ s := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [Psi_zero]
  · have h := Real.log_le_log hy hys
    have h2 := mul_le_mul_of_nonneg_left h hy.le
    unfold Psi
    linarith

theorem Psi_mono {s y Y : ℝ} (hs : 0 < s) (h1 : s ≤ y) (h2 : y ≤ Y) : Psi s y ≤ Psi s Y := by
  have hy : 0 < y := hs.trans_le h1
  have hY : 0 ≤ Y := hy.le.trans h2
  have e : Psi s Y - Psi s y = Psi y Y + (Real.log y - Real.log s) * (Y - y) := by
    unfold Psi; ring
  have h3 := Psi_nonneg hy hY
  have h4 : 0 ≤ (Real.log y - Real.log s) * (Y - y) :=
    mul_nonneg (sub_nonneg.mpr (Real.log_le_log hs h1)) (sub_nonneg.mpr h2)
  linarith

theorem logsum_aux {s y S Y : ℝ} (hs : 0 < s) (hy : 0 < y) (hS : 0 < S) (hY : 0 < Y) :
    y - s * Y / S ≤ y * (Real.log y - Real.log s) - y * (Real.log Y - Real.log S) := by
  have hpos : 0 < y * S / (s * Y) := by positivity
  have h := Real.one_sub_inv_le_log_of_pos hpos
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hy.ne' hS.ne',
    Real.log_mul hs.ne' hY.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hy.le
  have e : y * (1 - (y * S / (s * Y))⁻¹) = y - s * Y / S := by field_simp
  rw [e] at h2
  linarith

/-- The log-sum inequality: `Ψ` is subadditive in the pair `(s, y)`. -/
theorem Psi_add_le {s₁ s₂ y₁ y₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hy₁ : 0 ≤ y₁)
    (hy₂ : 0 ≤ y₂) : Psi (s₁ + s₂) (y₁ + y₂) ≤ Psi s₁ y₁ + Psi s₂ y₂ := by
  have hS : 0 < s₁ + s₂ := add_pos hs₁ hs₂
  rcases hy₁.eq_or_lt with rfl | hy₁
  · rw [zero_add, Psi_zero]
    have h := Real.log_le_log hs₂ (by linarith : s₂ ≤ s₁ + s₂)
    have h2 := mul_le_mul_of_nonneg_left h hy₂
    unfold Psi
    linarith
  rcases hy₂.eq_or_lt with rfl | hy₂
  · rw [add_zero, Psi_zero]
    have h := Real.log_le_log hs₁ (by linarith : s₁ ≤ s₁ + s₂)
    have h2 := mul_le_mul_of_nonneg_left h hy₁.le
    unfold Psi
    linarith
  have hY : 0 < y₁ + y₂ := add_pos hy₁ hy₂
  have k1 := logsum_aux hs₁ hy₁ hS hY
  have k2 := logsum_aux hs₂ hy₂ hS hY
  have e : s₁ * (y₁ + y₂) / (s₁ + s₂) + s₂ * (y₁ + y₂) / (s₁ + s₂) = y₁ + y₂ := by
    field_simp
  unfold Psi
  linarith

/-- The pointwise inequality behind the weak form of Rothaus' lemma. -/
theorem Psi_shift_le {s : ℝ} (hs : 0 < s) (a x : ℝ) :
    Psi (s + a ^ 2) ((x + a) ^ 2) ≤ Psi s (x ^ 2) + 4 * x ^ 2 + s := by
  have hP := Psi_nonneg hs (sq_nonneg x)
  rcases eq_or_ne a 0 with rfl | ha
  · have e : Psi (s + (0 : ℝ) ^ 2) ((x + 0) ^ 2) = Psi s (x ^ 2) := by norm_num
    rw [e]
    nlinarith [sq_nonneg x]
  have ha2 : 0 < a ^ 2 := by positivity
  have hsa : 0 < s + a ^ 2 := by positivity
  by_cases hG : 0 ≤ a ^ 2 + 2 * a * x
  · have h1 := Psi_add_le hs ha2 (sq_nonneg x) hG
    have h2 := Psi_le_sq ha2 hG
    have e1 : x ^ 2 + (a ^ 2 + 2 * a * x) = (x + a) ^ 2 := by ring
    have e2 : (a ^ 2 + 2 * a * x - a ^ 2) ^ 2 / a ^ 2 = 4 * x ^ 2 := by field_simp; ring
    rw [e1] at h1
    rw [e2] at h2
    linarith
  · have hB : a ^ 2 + 2 * a * x < 0 := not_le.mp hG
    have h4 : a ^ 2 < 4 * x ^ 2 := by nlinarith [sq_nonneg (2 * x + a)]
    have hlt : (x + a) ^ 2 ≤ x ^ 2 := by nlinarith
    by_cases hc : (x + a) ^ 2 ≤ s + a ^ 2
    · have h5 := Psi_le_self (sq_nonneg (x + a)) hc
      linarith
    · have hc' : s + a ^ 2 ≤ (x + a) ^ 2 := (not_le.mp hc).le
      have h1 := Psi_mono hsa hc' hlt
      have h2 := Psi_add_le hs ha2 (sq_nonneg x) le_rfl
      rw [add_zero, Psi_zero] at h2
      linarith

theorem exists_Psi_le {I : ℝ} (hI : 0 ≤ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ Psi s I ≤ ε ∧ s ≤ I + ε := by
  rcases hI.eq_or_lt with h | h
  · exact ⟨ε, hε, by rw [← h, Psi_zero], by linarith⟩
  · exact ⟨I, h, by rw [Psi_self]; exact hε.le, by linarith⟩

/-! ### Bounded continuous functions -/

/-! ### Removal of a regularization parameter -/

theorem log_le_two_sqrt {y : ℝ} (hy : 0 < y) : Real.log y ≤ 2 * Real.sqrt y := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)
  rw [Real.log_sqrt hy.le] at h1
  linarith

/-- Removal of the regularization parameter. -/
theorem le_of_forall_shift {a b m : ℝ} (hm : 0 ≤ m)
    (h : ∀ ε : ℝ, 0 < ε → a ≤ b + ε + ε * Real.log ((m + ε) / ε)) : a ≤ b := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 + 2 * Real.sqrt (m + 1) := ⟨_, rfl⟩
  have hκ1 : 1 ≤ κ := by
    have := Real.sqrt_nonneg (m + 1)
    linarith
  have hκ0 : 0 < κ := by linarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = min 1 (η / κ) := ⟨_, rfl⟩
  have he0 : 0 < e := by
    rw [he]
    exact lt_min one_pos (div_pos hη hκ0)
  have he1 : e ≤ 1 := by
    rw [he]
    exact min_le_left _ _
  have heκ : e * κ ≤ η := by
    have h1 : e ≤ η / κ := by
      rw [he]
      exact min_le_right _ _
    calc e * κ ≤ η / κ * κ := mul_le_mul_of_nonneg_right h1 hκ0.le
      _ = η := div_mul_cancel₀ _ hκ0.ne'
  have hε : 0 < e ^ 2 := by positivity
  have key := h (e ^ 2) hε
  have hsq : e ^ 2 ≤ e := by nlinarith
  have hme : 0 < m + e ^ 2 := add_pos_of_nonneg_of_pos hm hε
  have hlog : e ^ 2 * Real.log ((m + e ^ 2) / e ^ 2) ≤ 2 * e * Real.sqrt (m + 1) := by
    have hy : 0 < (m + e ^ 2) / e ^ 2 := div_pos hme hε
    have h1 := log_le_two_sqrt hy
    have h2 : Real.sqrt ((m + e ^ 2) / e ^ 2) = Real.sqrt (m + e ^ 2) / e := by
      rw [Real.sqrt_div hme.le, Real.sqrt_sq he0.le]
    have h3 : Real.sqrt (m + e ^ 2) ≤ Real.sqrt (m + 1) := Real.sqrt_le_sqrt (by nlinarith)
    rw [h2] at h1
    calc e ^ 2 * Real.log ((m + e ^ 2) / e ^ 2)
        ≤ e ^ 2 * (2 * (Real.sqrt (m + e ^ 2) / e)) := mul_le_mul_of_nonneg_left h1 hε.le
      _ = 2 * e * Real.sqrt (m + e ^ 2) := by field_simp
      _ ≤ 2 * e * Real.sqrt (m + 1) := mul_le_mul_of_nonneg_left h3 (by positivity)
  calc a ≤ b + e ^ 2 + e ^ 2 * Real.log ((m + e ^ 2) / e ^ 2) := key
    _ ≤ b + e + 2 * e * Real.sqrt (m + 1) := by linarith
    _ = b + e * κ := by
        rw [hκ]
        ring
    _ ≤ b + η := by linarith

/-! ### Entropy: weak Rothaus lemma, positivity, constants -/

section EntropyTools

variable {X : Type*} [MeasurableSpace X]

theorem BM.psi {F : X → ℝ} (hF : BM F) (s : ℝ) : BM (fun x => Psi s (F x)) :=
  hF.comp (continuous_Psi s)

theorem Ent_Psi_eq {μ : Measure X} (g : X → ℝ) (s : ℝ) :
    ∫ x, g x * Real.log (g x) ∂μ - (∫ x, g x ∂μ) * Real.log s - ∫ x, g x ∂μ + s =
      Ent μ g + Psi s (∫ x, g x ∂μ) := by
  unfold Ent Psi
  ring

/-- A weak form of Rothaus' lemma: `Ent((g + a)²) ≤ Ent(g²) + 5 ∫ g²`. -/
theorem Ent_shift_le {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ} (hg : BM g) (a : ℝ) :
    Ent μ (fun x => (g x + a) ^ 2) ≤ Ent μ (fun x => g x ^ 2) + 5 * ∫ x, g x ^ 2 ∂μ := by
  have hg2 : BM (fun x => g x ^ 2) := hg.sq
  have hga : BM (fun x => (g x + a) ^ 2) := (hg.add (BM.const a)).sq
  have key : ∀ s : ℝ, 0 < s → Ent μ (fun x => (g x + a) ^ 2) ≤
      Ent μ (fun x => g x ^ 2) + Psi s (∫ x, g x ^ 2 ∂μ) + 4 * ∫ x, g x ^ 2 ∂μ + s := by
    intro s hs
    have a1 := Ent_le_integral_Psi (μ := μ) hga (fun x => sq_nonneg _)
      (by positivity : 0 < s + a ^ 2)
    have i1 := (hg2.psi s).integrable μ
    have i2 : Integrable (fun x => 4 * g x ^ 2) μ := (hg2.integrable μ).const_mul 4
    have i12 : Integrable (fun x => Psi s (g x ^ 2) + 4 * g x ^ 2) μ := i1.add i2
    have a2 : ∫ x, Psi (s + a ^ 2) ((g x + a) ^ 2) ∂μ ≤
        ∫ x, (Psi s (g x ^ 2) + 4 * g x ^ 2 + s) ∂μ :=
      integral_mono ((hga.psi _).integrable μ) (i12.add (integrable_const s))
        (fun x => Psi_shift_le hs a (g x))
    rw [integral_add i12 (integrable_const s), integral_add i1 i2, integral_const_mul,
      integral_const, integral_Psi hg2, Ent_Psi_eq] at a2
    simp only [probReal_univ, smul_eq_mul, one_mul] at a2
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs, h1, h2⟩ :=
    exists_Psi_le (integral_nonneg (fun x => sq_nonneg (g x)) : 0 ≤ ∫ x, g x ^ 2 ∂μ) (half_pos hε)
  linarith [key s hs]

theorem Ent_nonneg {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ} (hg : BM g)
    (hg0 : ∀ x, 0 ≤ g x) : 0 ≤ Ent μ g := by
  have hm : 0 ≤ ∫ x, g x ∂μ := integral_nonneg hg0
  rcases hm.eq_or_lt with h | h
  · have h0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg0 (hg.integrable μ)).mp h.symm
    have h1 : (fun x => g x * Real.log (g x)) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [h0] with x hx
      have hx' : g x = 0 := hx
      rw [hx', zero_mul]
    unfold Ent
    rw [integral_congr_ae h1, ← h]
    simp
  · rw [Ent_eq_integral_Psi hg]
    exact integral_nonneg fun x => Psi_nonneg h (hg0 x)

/-- Adding a positive constant does not increase the entropy. -/
theorem Ent_add_const_le {μ : Measure X} [IsProbabilityMeasure μ] {g : X → ℝ} (hg : BM g)
    (hg0 : ∀ x, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε) : Ent μ (fun x => g x + ε) ≤ Ent μ g := by
  have hgε : BM (fun x => g x + ε) := hg.add (BM.const ε)
  have key : ∀ s : ℝ, 0 < s → Ent μ (fun x => g x + ε) ≤ Ent μ g + Psi s (∫ x, g x ∂μ) := by
    intro s hs
    have a1 := Ent_le_integral_Psi (μ := μ) hgε (fun x => by linarith [hg0 x])
      (by positivity : 0 < s + ε)
    have a2 : ∫ x, Psi (s + ε) (g x + ε) ∂μ ≤ ∫ x, Psi s (g x) ∂μ :=
      integral_mono ((hgε.psi _).integrable μ) ((hg.psi s).integrable μ) (fun x => by
        have h := Psi_add_le hs hε (hg0 x) hε.le
        rw [Psi_self] at h
        linarith)
    rw [integral_Psi hg, Ent_Psi_eq] at a2
    linarith
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨s, hs, h1, -⟩ := exists_Psi_le (integral_nonneg hg0 : 0 ≤ ∫ x, g x ∂μ) hη
  linarith [key s hs]

theorem BM.log_of_ge {G : X → ℝ} (hG : BM G) {δ : ℝ} (hδ : 0 < δ) (h : ∀ x, δ ≤ G x) :
    BM (fun x => Real.log (G x)) := by
  have hc : Continuous (fun v : ℝ => Real.log (max v δ)) :=
    Real.continuousOn_log.comp_continuous (continuous_id.max continuous_const)
      (fun v => Set.mem_compl_singleton_iff.mpr (lt_max_of_lt_right hδ).ne')
  have h1 := hG.comp hc
  have e : (fun x => Real.log (max (G x) δ)) = fun x => Real.log (G x) := by
    funext x
    rw [max_eq_left (h x)]
  rwa [e] at h1

end EntropyTools

/-! ### Tensorization of the entropy for a product of two probability measures -/

section Tensorization

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem BM.slice_left {F : X × Y → ℝ} (hF : BM F) (x : X) : BM (fun y => F (x, y)) :=
  hF.comp_measurable measurable_prodMk_left

theorem BM.slice_right {F : X × Y → ℝ} (hF : BM F) (y : Y) : BM (fun x => F (x, y)) :=
  hF.comp_measurable measurable_prodMk_right

theorem BM.integral_right {ν : Measure Y} [IsProbabilityMeasure ν] {F : X × Y → ℝ} (hF : BM F) :
    BM (fun x => ∫ y, F (x, y) ∂ν) := by
  obtain ⟨C, hC⟩ := hF.bdd
  refine ⟨hF.meas.stronglyMeasurable.integral_prod_right'.measurable, C, fun x => ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => F (x, y)) (C := C)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC (x, y))
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

theorem BM.integral_left {μ : Measure X} [IsProbabilityMeasure μ] {F : X × Y → ℝ} (hF : BM F) :
    BM (fun y => ∫ x, F (x, y) ∂μ) := by
  obtain ⟨C, hC⟩ := hF.bdd
  refine ⟨hF.meas.stronglyMeasurable.integral_prod_left'.measurable, C, fun y => ?_⟩
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => F (x, y)) (C := C)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC (x, y))
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

theorem BM.Ent_right {ν : Measure Y} [IsProbabilityMeasure ν] {F : X × Y → ℝ} (hF : BM F) :
    BM (fun x => Ent ν (fun y => F (x, y))) :=
  (hF.mul_log.integral_right (ν := ν)).sub (hF.integral_right (ν := ν)).mul_log

theorem BM.Ent_left {μ : Measure X} [IsProbabilityMeasure μ] {F : X × Y → ℝ} (hF : BM F) :
    BM (fun y => Ent μ (fun x => F (x, y))) :=
  (hF.mul_log.integral_left (μ := μ)).sub (hF.integral_left (μ := μ)).mul_log

theorem tensor_pointwise {F F₁ F₂ m : ℝ} (hF : 0 < F) (hF₁ : 0 < F₁) (hF₂ : 0 < F₂) (hm : 0 < m) :
    F * Real.log F₁ + F * Real.log F₂ - F * Real.log m ≤
      F * Real.log F - F + F₂ * F₁ * m⁻¹ := by
  have hz : 0 < F * m / (F₁ * F₂) := by positivity
  have h := Real.one_sub_inv_le_log_of_pos hz
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hF.ne' hm.ne',
    Real.log_mul hF₁.ne' hF₂.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hF.le
  have e : F * (1 - (F * m / (F₁ * F₂))⁻¹) = F - F₂ * F₁ * m⁻¹ := by
    field_simp
  rw [e] at h2
  linarith

/-- Tensorization of the entropy, for functions bounded below by a positive constant. -/
theorem Ent_prod_le_of_pos {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {F : X × Y → ℝ} (hF : BM F) {δ : ℝ} (hδ : 0 < δ)
    (hFδ : ∀ p, δ ≤ F p) :
    Ent (μ.prod ν) F ≤
      ∫ y, Ent μ (fun x => F (x, y)) ∂ν + ∫ x, Ent ν (fun y => F (x, y)) ∂μ := by
  set F₁ : Y → ℝ := fun y => ∫ x, F (x, y) ∂μ with hF₁def
  set F₂ : X → ℝ := fun x => ∫ y, F (x, y) ∂ν with hF₂def
  set m : ℝ := ∫ p, F p ∂(μ.prod ν) with hmdef
  set L : ℝ := ∫ p, F p * Real.log (F p) ∂(μ.prod ν) with hLdef
  have hB₁ : BM F₁ := hF.integral_left
  have hB₂ : BM F₂ := hF.integral_right
  have hF₁δ : ∀ y, δ ≤ F₁ y := fun y => by
    have h := integral_mono (integrable_const δ) ((hF.slice_right y).integrable μ)
      (fun x => hFδ (x, y))
    rwa [integral_const, probReal_univ, one_smul] at h
  have hF₂δ : ∀ x, δ ≤ F₂ x := fun x => by
    have h := integral_mono (integrable_const δ) ((hF.slice_left x).integrable ν)
      (fun y => hFδ (x, y))
    rwa [integral_const, probReal_univ, one_smul] at h
  have hm₁ : m = ∫ y, F₁ y ∂ν := integral_prod_symm _ (hF.integrable _)
  have hm₂ : m = ∫ x, F₂ x ∂μ := integral_prod _ (hF.integrable _)
  have hmδ : δ ≤ m := by
    have h := integral_mono (integrable_const δ) (hB₁.integrable ν) hF₁δ
    rwa [integral_const, probReal_univ, one_smul, ← hm₁] at h
  have hmpos : 0 < m := lt_of_lt_of_le hδ hmδ
  -- the entropies
  have e1 : ∫ y, Ent μ (fun x => F (x, y)) ∂ν = L - ∫ y, F₁ y * Real.log (F₁ y) ∂ν := by
    have hL : L = ∫ y, ∫ x, F (x, y) * Real.log (F (x, y)) ∂μ ∂ν :=
      integral_prod_symm _ (hF.mul_log.integrable _)
    rw [hL, ← integral_sub ((hF.mul_log.integral_left (μ := μ)).integrable ν)
      (hB₁.mul_log.integrable ν)]
    rfl
  have e2 : ∫ x, Ent ν (fun y => F (x, y)) ∂μ = L - ∫ x, F₂ x * Real.log (F₂ x) ∂μ := by
    have hL : L = ∫ x, ∫ y, F (x, y) * Real.log (F (x, y)) ∂ν ∂μ :=
      integral_prod _ (hF.mul_log.integrable _)
    rw [hL, ← integral_sub ((hF.mul_log.integral_right (ν := ν)).integrable μ)
      (hB₂.mul_log.integrable μ)]
    rfl
  have e3 : Ent (μ.prod ν) F = L - m * Real.log m := rfl
  -- the four terms of the pointwise inequality
  have hlog₁ : BM (fun p : X × Y => Real.log (F₁ p.2)) :=
    (hB₁.log_of_ge hδ hF₁δ).comp_measurable measurable_snd
  have hlog₂ : BM (fun p : X × Y => Real.log (F₂ p.1)) :=
    (hB₂.log_of_ge hδ hF₂δ).comp_measurable measurable_fst
  have hA : BM (fun p : X × Y => F p * Real.log (F₁ p.2)) := hF.mul hlog₁
  have hBt : BM (fun p : X × Y => F p * Real.log (F₂ p.1)) := hF.mul hlog₂
  have hC : BM (fun p : X × Y => F p * Real.log m) := hF.mul (BM.const _)
  have hE : BM (fun p : X × Y => F₂ p.1 * F₁ p.2 * m⁻¹) :=
    ((hB₂.comp_measurable measurable_fst).mul (hB₁.comp_measurable measurable_snd)).mul
      (BM.const _)
  have iA : ∫ p, F p * Real.log (F₁ p.2) ∂(μ.prod ν) = ∫ y, F₁ y * Real.log (F₁ y) ∂ν := by
    rw [integral_prod_symm _ (hA.integrable _)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show ∫ x, F (x, y) * Real.log (F₁ y) ∂μ = F₁ y * Real.log (F₁ y)
    rw [integral_mul_const]
  have iB : ∫ p, F p * Real.log (F₂ p.1) ∂(μ.prod ν) = ∫ x, F₂ x * Real.log (F₂ x) ∂μ := by
    rw [integral_prod _ (hBt.integrable _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ∫ y, F (x, y) * Real.log (F₂ x) ∂ν = F₂ x * Real.log (F₂ x)
    rw [integral_mul_const]
  have iC : ∫ p, F p * Real.log m ∂(μ.prod ν) = m * Real.log m := integral_mul_const _ _
  have iE : ∫ p, F₂ p.1 * F₁ p.2 * m⁻¹ ∂(μ.prod ν) = m := by
    rw [integral_mul_const, integral_prod_mul, ← hm₁, ← hm₂]
    field_simp
  have hmono : ∫ p, (F p * Real.log (F₁ p.2) + F p * Real.log (F₂ p.1) - F p * Real.log m)
      ∂(μ.prod ν) ≤ ∫ p, (F p * Real.log (F p) - F p + F₂ p.1 * F₁ p.2 * m⁻¹) ∂(μ.prod ν) :=
    integral_mono (((hA.add hBt).sub hC).integrable _)
      (((hF.mul_log.sub hF).add hE).integrable _)
      (fun p => tensor_pointwise (lt_of_lt_of_le hδ (hFδ p)) (lt_of_lt_of_le hδ (hF₁δ p.2))
        (lt_of_lt_of_le hδ (hF₂δ p.1)) hmpos)
  rw [integral_sub ((hA.add hBt).integrable _) (hC.integrable _),
    integral_add (hA.integrable _) (hBt.integrable _),
    integral_add ((hF.mul_log.sub hF).integrable _) (hE.integrable _),
    integral_sub (hF.mul_log.integrable _) (hF.integrable _), iA, iB, iC, iE] at hmono
  rw [e1, e2, e3]
  linarith

/-- Tensorization of the entropy for a product of two probability measures. -/
theorem Ent_prod_le {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {F : X × Y → ℝ} (hF : BM F) (hF0 : ∀ p, 0 ≤ F p) :
    Ent (μ.prod ν) F ≤
      ∫ y, Ent μ (fun x => F (x, y)) ∂ν + ∫ x, Ent ν (fun y => F (x, y)) ∂μ := by
  refine le_of_forall_shift (m := ∫ p, F p ∂(μ.prod ν)) (integral_nonneg hF0) fun ε hε => ?_
  have hFε : BM (fun p : X × Y => F p + ε) := hF.add (BM.const ε)
  have h1 := Ent_le_Ent_add (μ := μ.prod ν) hF hF0 hε
  have h2 := Ent_prod_le_of_pos (μ := μ) (ν := ν) hFε hε (fun p => by linarith [hF0 p])
  have h3 : ∫ y, Ent μ (fun x => F (x, y) + ε) ∂ν ≤ ∫ y, Ent μ (fun x => F (x, y)) ∂ν :=
    integral_mono ((hFε.Ent_left (μ := μ)).integrable ν) ((hF.Ent_left (μ := μ)).integrable ν)
      (fun y => Ent_add_const_le (hF.slice_right y) (fun x => hF0 _) hε)
  have h4 : ∫ x, Ent ν (fun y => F (x, y) + ε) ∂μ ≤ ∫ x, Ent ν (fun y => F (x, y)) ∂μ :=
    integral_mono ((hFε.Ent_right (ν := ν)).integrable μ) ((hF.Ent_right (ν := ν)).integrable μ)
      (fun x => Ent_add_const_le (hF.slice_left x) (fun y => hF0 _) hε)
  linarith

end Tensorization

/-! ### Hardy's inequality in Muckenhoupt's form -/

section Hardy

theorem hasDerivAt_primitive {c ℓ : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioo c ℓ)) {a x : ℝ}
    (ha : a ∈ Set.Ioo c ℓ) (hx : x ∈ Set.Ioo c ℓ) :
    HasDerivAt (fun y => ∫ s in a..y, f s) (f x) x := by
  have hsub : Set.uIcc a x ⊆ Set.Ioo c ℓ := Set.ordConnected_Ioo.uIcc_subset ha hx
  exact intervalIntegral.integral_hasDerivAt_right ((hf.mono hsub).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hf.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem monotoneOn_of_hasDerivAt {L : ℝ} {f f' : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt f (f' x) x)
    (h0 : ∀ x ∈ Set.Icc (0 : ℝ) L, 0 ≤ f' x) : MonotoneOn f (Set.Icc 0 L) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 L)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Icc] at hx
    exact (h x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    rw [(h x (Set.Ioo_subset_Icc_self hx)).deriv]
    exact h0 x (Set.Ioo_subset_Icc_self hx)

theorem antitoneOn_of_hasDerivAt {L : ℝ} {f f' : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt f (f' x) x)
    (h0 : ∀ x ∈ Set.Icc (0 : ℝ) L, f' x ≤ 0) : AntitoneOn f (Set.Icc 0 L) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Icc] at hx
    exact (h x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hx
    rw [(h x (Set.Ioo_subset_Icc_self hx)).deriv]
    exact h0 x (Set.Ioo_subset_Icc_self hx)

/-- Hardy's inequality on `[0, L]` with the regularized weight `N + ε`. -/
theorem hardy_eps {c ℓ L B Tt ε : ℝ} (hc : c < 0) (hL : 0 < L) (hLℓ : L < ℓ) (hε : 0 < ε)
    {n w ψ dψ : ℝ → ℝ}
    (hn : ContinuousOn n (Set.Ioo c ℓ)) (hw : ContinuousOn w (Set.Ioo c ℓ))
    (hdψ : ContinuousOn dψ (Set.Ioo c ℓ))
    (hψ : ∀ x ∈ Set.Ioo c ℓ, HasDerivAt ψ (dψ x) x) (hψ0 : ψ 0 = 0)
    (hn0 : ∀ x ∈ Set.Icc 0 L, 0 ≤ n x) (hw0 : ∀ x ∈ Set.Ioo c ℓ, 0 < w x)
    (hT0 : ∀ x ∈ Set.Icc 0 L, 0 ≤ Tt - ∫ s in (0 : ℝ)..x, n s)
    (hB : ∀ x ∈ Set.Icc 0 L,
      (∫ s in (0 : ℝ)..x, 1 / w s) * (Tt - ∫ s in (0 : ℝ)..x, n s) ≤ B) :
    ∫ x in (0 : ℝ)..L, ψ x ^ 2 * n x ≤
      4 * (B + ε * Tt) * ∫ x in (0 : ℝ)..L, dψ x ^ 2 * w x := by
  have h0c : (0 : ℝ) ∈ Set.Ioo c ℓ := ⟨hc, hL.trans hLℓ⟩
  have hsub : Set.Icc 0 L ⊆ Set.Ioo c ℓ := fun x hx =>
    ⟨lt_of_lt_of_le hc hx.1, lt_of_le_of_lt hx.2 hLℓ⟩
  have hLmem : L ∈ Set.Icc (0 : ℝ) L := ⟨hL.le, le_rfl⟩
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) L := ⟨le_rfl, hL.le⟩
  have hψc : ContinuousOn ψ (Set.Ioo c ℓ) := fun x hx =>
    (hψ x hx).continuousAt.continuousWithinAt
  have hiw : ContinuousOn (fun s => 1 / w s) (Set.Ioo c ℓ) :=
    continuousOn_const.div hw (fun x hx => (hw0 x hx).ne')
  -- the function `N`
  set N : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, 1 / w s with hNdef
  have hNd : ∀ x ∈ Set.Ioo c ℓ, HasDerivAt N (1 / w x) x := fun x hx =>
    hasDerivAt_primitive hiw h0c hx
  have hNnn : ∀ x ∈ Set.Icc 0 L, 0 ≤ N x := by
    intro x hx
    refine intervalIntegral.integral_nonneg hx.1 (fun s hs => ?_)
    exact (div_pos one_pos (hw0 s (hsub ⟨hs.1, hs.2.trans hx.2⟩))).le
  have hNc : ContinuousOn N (Set.Ioo c ℓ) := fun x hx =>
    (hNd x hx).continuousAt.continuousWithinAt
  set q : ℝ → ℝ := fun x => Real.sqrt (N x + ε) with hqdef
  have hqpos : ∀ x ∈ Set.Icc 0 L, 0 < q x := fun x hx =>
    Real.sqrt_pos.mpr (by linarith [hNnn x hx])
  have hqsq : ∀ x ∈ Set.Icc 0 L, q x ^ 2 = N x + ε := fun x hx =>
    Real.sq_sqrt (by linarith [hNnn x hx])
  have hqd : ∀ x ∈ Set.Icc 0 L, HasDerivAt q (1 / w x / (2 * q x)) x := by
    intro x hx
    have hne : N x + ε ≠ 0 := by linarith [hNnn x hx]
    exact ((hNd x (hsub hx)).add_const ε).sqrt hne
  have hqc : ContinuousOn q (Set.Ioo c ℓ) :=
    Real.continuous_sqrt.comp_continuousOn (hNc.add continuousOn_const)
  -- the function `T`
  set T : ℝ → ℝ := fun x => Tt - ∫ s in (0 : ℝ)..x, n s with hTdef
  have hTd : ∀ x ∈ Set.Ioo c ℓ, HasDerivAt T (-n x) x := fun x hx =>
    (hasDerivAt_primitive hn h0c hx).const_sub Tt
  have hT0' : ∀ x ∈ Set.Icc 0 L, 0 ≤ T x := hT0
  have hB' : ∀ x ∈ Set.Icc 0 L, N x * T x ≤ B := hB
  have hTle : ∀ x ∈ Set.Icc 0 L, T x ≤ Tt := by
    intro x hx
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..x, n s :=
      intervalIntegral.integral_nonneg hx.1 (fun s hs => hn0 s ⟨hs.1, hs.2.trans hx.2⟩)
    show Tt - ∫ s in (0 : ℝ)..x, n s ≤ Tt
    linarith
  have hTt0 : 0 ≤ Tt := (hT0' L hLmem).trans (hTle L hLmem)
  have hB0 : 0 ≤ B := by
    have h1 := hB' 0 h0mem
    have h2 : N 0 = 0 := intervalIntegral.integral_same
    rw [h2, zero_mul] at h1
    exact h1
  obtain ⟨Bε, hBεdef⟩ : ∃ Bε : ℝ, Bε = B + ε * Tt := ⟨_, rfl⟩
  have hBε0 : 0 ≤ Bε := by
    rw [hBεdef]
    positivity
  have hqT : ∀ x ∈ Set.Icc 0 L, q x ^ 2 * T x ≤ Bε := by
    intro x hx
    rw [hqsq x hx, hBεdef]
    have h1 := hB' x hx
    have h2 := hTle x hx
    have h3 := hT0' x hx
    nlinarith [mul_nonneg hε.le (sub_nonneg.mpr h2)]
  -- the functions `Ψ` and `U`
  have hgΨ : ContinuousOn (fun s => dψ s ^ 2 * w s * q s) (Set.Ioo c ℓ) :=
    ((hdψ.pow 2).mul hw).mul hqc
  set Ψ : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, dψ s ^ 2 * w s * q s with hΨdef
  have hΨd : ∀ x ∈ Set.Ioo c ℓ, HasDerivAt Ψ (dψ x ^ 2 * w x * q x) x := fun x hx =>
    hasDerivAt_primitive hgΨ h0c hx
  have hΨ0 : Ψ 0 = 0 := intervalIntegral.integral_same
  have hgU : ContinuousOn (fun s => q s * n s) (Set.Ioo c ℓ) := hqc.mul hn
  set U : ℝ → ℝ := fun x => (∫ s in (0 : ℝ)..L, q s * n s) - ∫ s in (0 : ℝ)..x, q s * n s
    with hUdef
  have hUd : ∀ x ∈ Set.Ioo c ℓ, HasDerivAt U (-(q x * n x)) x := fun x hx =>
    (hasDerivAt_primitive hgU h0c hx).const_sub _
  have hUL : U L = 0 := sub_self _
  -- step 1: `ψ² ≤ 2 q Ψ`
  have H1 : ∀ x ∈ Set.Icc 0 L, ψ x ^ 2 ≤ 2 * q x * Ψ x := by
    have hRd : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt (fun y => 2 * Ψ y - ψ y ^ 2 / q y)
        ((2 * dψ x * w x * q x ^ 2 - ψ x) ^ 2 / (2 * w x * q x ^ 3)) x := by
      intro x hx
      have hq := hqpos x hx
      have hwx := hw0 x (hsub hx)
      have hq' := hq.ne'
      have hw' := hwx.ne'
      have hψ2 : HasDerivAt (fun y => ψ y ^ 2) (2 * ψ x * dψ x) x := by
        have h := (hψ x (hsub hx)).pow 2
        refine h.congr_deriv ?_
        norm_num
      have h1 := (hΨd x (hsub hx)).const_mul 2
      have h2 := hψ2.div (hqd x hx) hq'
      refine (h1.sub h2).congr_deriv ?_
      field_simp
      ring
    have hmono := monotoneOn_of_hasDerivAt hRd (fun x hx => by
      have hq := hqpos x hx
      have hwx := hw0 x (hsub hx)
      positivity)
    intro x hx
    have h : 2 * Ψ 0 - ψ 0 ^ 2 / q 0 ≤ 2 * Ψ x - ψ x ^ 2 / q x := hmono h0mem hx hx.1
    have hq := hqpos x hx
    rw [hΨ0, hψ0] at h
    have h' : ψ x ^ 2 / q x ≤ 2 * Ψ x := by
      have e : (2 : ℝ) * 0 - 0 ^ 2 / q 0 = 0 := by norm_num
      rw [e] at h
      linarith
    rw [div_le_iff₀ hq] at h'
    linarith
  -- step 2: `q U ≤ 2 Bε`
  have H2 : ∀ x ∈ Set.Icc 0 L, q x * U x ≤ 2 * Bε := by
    have hVd : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt (fun y => U y - q y * T y - Bε / q y)
        ((Bε - q x ^ 2 * T x) / (2 * w x * q x ^ 3)) x := by
      intro x hx
      have hq := hqpos x hx
      have hwx := hw0 x (hsub hx)
      have hq' := hq.ne'
      have hw' := hwx.ne'
      have h1 := (hUd x (hsub hx)).sub ((hqd x hx).mul (hTd x (hsub hx)))
      have h2 := (hasDerivAt_const x Bε).div (hqd x hx) hq'
      refine (h1.sub h2).congr_deriv ?_
      field_simp
      ring
    have hmono := monotoneOn_of_hasDerivAt hVd (fun x hx => by
      have hq := hqpos x hx
      have hwx := hw0 x (hsub hx)
      have h1 := hqT x hx
      exact div_nonneg (by linarith) (by positivity))
    intro x hx
    have h : U x - q x * T x - Bε / q x ≤ U L - q L * T L - Bε / q L := hmono hx hLmem hx.2
    have hq := hqpos x hx
    have hqL := hqpos L hLmem
    have h4 : 0 ≤ q L * T L := mul_nonneg hqL.le (hT0' L hLmem)
    have h5 : 0 ≤ Bε / q L := div_nonneg hBε0 hqL.le
    rw [hUL] at h
    have h6 : U x ≤ q x * T x + Bε / q x := by linarith
    have h7 := hqT x hx
    calc q x * U x ≤ q x * (q x * T x + Bε / q x) := mul_le_mul_of_nonneg_left h6 hq.le
      _ = q x ^ 2 * T x + Bε := by
          field_simp
      _ ≤ 2 * Bε := by linarith
  -- step 3
  have hgA : ContinuousOn (fun s => ψ s ^ 2 * n s) (Set.Ioo c ℓ) := (hψc.pow 2).mul hn
  have hgB : ContinuousOn (fun s => dψ s ^ 2 * w s) (Set.Ioo c ℓ) := (hdψ.pow 2).mul hw
  have hWd : ∀ x ∈ Set.Icc (0 : ℝ) L, HasDerivAt
      (fun y => (∫ s in (0 : ℝ)..y, ψ s ^ 2 * n s) -
        4 * Bε * (∫ s in (0 : ℝ)..y, dψ s ^ 2 * w s) + 2 * (Ψ y * U y))
      (n x * (ψ x ^ 2 - 2 * q x * Ψ x) + 2 * (dψ x ^ 2 * w x) * (q x * U x - 2 * Bε)) x := by
    intro x hx
    have h1 := hasDerivAt_primitive hgA h0c (hsub hx)
    have h2 := (hasDerivAt_primitive hgB h0c (hsub hx)).const_mul (4 * Bε)
    have h3 := ((hΨd x (hsub hx)).mul (hUd x (hsub hx))).const_mul 2
    refine ((h1.sub h2).add h3).congr_deriv ?_
    ring
  have hanti := antitoneOn_of_hasDerivAt hWd (fun x hx => by
    have hwx := hw0 x (hsub hx)
    have a1 := H1 x hx
    have a2 := H2 x hx
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (hn0 x hx) (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)))
  have hfin : (∫ s in (0 : ℝ)..L, ψ s ^ 2 * n s) -
      4 * Bε * (∫ s in (0 : ℝ)..L, dψ s ^ 2 * w s) + 2 * (Ψ L * U L) ≤
      (∫ s in (0 : ℝ)..(0 : ℝ), ψ s ^ 2 * n s) -
        4 * Bε * (∫ s in (0 : ℝ)..(0 : ℝ), dψ s ^ 2 * w s) + 2 * (Ψ 0 * U 0) :=
    hanti h0mem hLmem hL.le
  rw [hUL, hΨ0, intervalIntegral.integral_same, intervalIntegral.integral_same] at hfin
  rw [← hBεdef]
  linarith

/-- Hardy's inequality on `[0, L]`: if `N(x) · ν([x, ℓ)) ≤ B`, then
`∫₀ᴸ ψ² dν ≤ 4 B ∫₀ᴸ ψ'² w`. -/
theorem hardy {c ℓ L B Tt : ℝ} (hc : c < 0) (hL : 0 < L) (hLℓ : L < ℓ)
    {n w ψ dψ : ℝ → ℝ}
    (hn : ContinuousOn n (Set.Ioo c ℓ)) (hw : ContinuousOn w (Set.Ioo c ℓ))
    (hdψ : ContinuousOn dψ (Set.Ioo c ℓ))
    (hψ : ∀ x ∈ Set.Ioo c ℓ, HasDerivAt ψ (dψ x) x) (hψ0 : ψ 0 = 0)
    (hn0 : ∀ x ∈ Set.Icc 0 L, 0 ≤ n x) (hw0 : ∀ x ∈ Set.Ioo c ℓ, 0 < w x)
    (hT0 : ∀ x ∈ Set.Icc 0 L, 0 ≤ Tt - ∫ s in (0 : ℝ)..x, n s)
    (hB : ∀ x ∈ Set.Icc 0 L,
      (∫ s in (0 : ℝ)..x, 1 / w s) * (Tt - ∫ s in (0 : ℝ)..x, n s) ≤ B) :
    ∫ x in (0 : ℝ)..L, ψ x ^ 2 * n x ≤ 4 * B * ∫ x in (0 : ℝ)..L, dψ x ^ 2 * w x := by
  have hI : 0 ≤ ∫ x in (0 : ℝ)..L, dψ x ^ 2 * w x :=
    intervalIntegral.integral_nonneg hL.le (fun s hs =>
      mul_nonneg (sq_nonneg _) (hw0 s ⟨lt_of_lt_of_le hc hs.1, lt_of_le_of_lt hs.2 hLℓ⟩).le)
  have hTt0 : 0 ≤ Tt := by
    have h := hT0 0 ⟨le_rfl, hL.le⟩
    rw [intervalIntegral.integral_same, sub_zero] at h
    exact h
  obtain ⟨I, hIdef⟩ : ∃ I : ℝ, I = ∫ x in (0 : ℝ)..L, dψ x ^ 2 * w x := ⟨_, rfl⟩
  rw [← hIdef] at hI ⊢
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hpos : 0 < 4 * Tt * I + 1 := by positivity
  have h := hardy_eps hc hL hLℓ (div_pos hη hpos) hn hw hdψ hψ hψ0 hn0 hw0 hT0 hB
  rw [← hIdef] at h
  have e : 4 * (B + η / (4 * Tt * I + 1) * Tt) * I =
      4 * B * I + η * (4 * Tt * I / (4 * Tt * I + 1)) := by
    field_simp
  have h2 : 4 * Tt * I / (4 * Tt * I + 1) ≤ 1 := by
    rw [div_le_one hpos]
    linarith
  have h3 : η * (4 * Tt * I / (4 * Tt * I + 1)) ≤ η := by
    have := mul_le_mul_of_nonneg_left h2 hη.le
    linarith
  linarith

end Hardy

/-! ### A one-dimensional weighted log-Sobolev inequality from a Hardy-type condition -/

section OneDim

theorem Ent_eq_zero_of_integral_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {g : X → ℝ} (hg : BM g) (hg0 : ∀ x, 0 ≤ g x)
    (h : ∫ x, g x ∂μ = 0) : Ent μ g = 0 := by
  have h0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg0 (hg.integrable μ)).mp h
  have h1 : (fun x => g x * Real.log (g x)) =ᵐ[μ] fun _ => (0 : ℝ) := by
    filter_upwards [h0] with x hx
    have hx' : g x = 0 := hx
    rw [hx', zero_mul]
  unfold Ent
  rw [integral_congr_ae h1, h]
  simp

theorem BM.mul_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} {F ρ : X → ℝ}
    (hF : BM F) (hρ : Integrable ρ μ) : Integrable (fun s => F s * ρ s) μ := by
  obtain ⟨C, hC⟩ := hF.bdd
  refine Integrable.mono' (hρ.norm.const_mul C)
    (hF.meas.aestronglyMeasurable.mul hρ.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem integral_withDensity_ofReal {ρ : ℝ → ℝ} (hρm : Measurable ρ) (hρ0 : ∀ s, 0 ≤ ρ s)
    (F : ℝ → ℝ) :
    ∫ s, F s ∂(volume.withDensity (fun s => ENNReal.ofReal (ρ s))) = ∫ s, F s * ρ s := by
  rw [integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal
    (ae_of_all _ fun s => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  simp only [ENNReal.toReal_ofReal (hρ0 s), smul_eq_mul]
  ring

/-- If `∫ e^h ρ ≤ K`, then `∫_x^ℓ h ρ ≤ T log (K / T)` with `T = ∫_x^ℓ ρ`. -/
theorem tail_log_bound {ρ h : ℝ → ℝ} {K x ℓ : ℝ} (hxℓ : x ≤ ℓ)
    (hρ0 : ∀ s, 0 ≤ ρ s) (hρ : Integrable ρ) (hhρ : Integrable (fun s => h s * ρ s))
    (hexp : Integrable (fun s => Real.exp (h s) * ρ s)) (hK : ∫ s, Real.exp (h s) * ρ s ≤ K)
    (hT : 0 < ∫ s in x..ℓ, ρ s) (hK0 : 0 < K) :
    ∫ s in x..ℓ, h s * ρ s ≤ (∫ s in x..ℓ, ρ s) * Real.log (K / ∫ s in x..ℓ, ρ s) := by
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = ∫ s in x..ℓ, ρ s := ⟨_, rfl⟩
  rw [← hTdef] at hT ⊢
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = K / T := ⟨_, rfl⟩
  have hlampos : 0 < lam := by
    rw [hlam]
    exact div_pos hK0 hT
  have hpt : ∀ s, h s * ρ s ≤
      (Real.log lam - 1) * ρ s + lam⁻¹ * (Real.exp (h s) * ρ s) := by
    intro s
    have h1 := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (h s)) hlampos)
    rw [Real.log_div (Real.exp_pos _).ne' hlampos.ne', Real.log_exp] at h1
    have e : Real.exp (h s) / lam = lam⁻¹ * Real.exp (h s) := by rw [div_eq_inv_mul]
    have h2 : h s ≤ Real.log lam - 1 + lam⁻¹ * Real.exp (h s) := by linarith
    calc h s * ρ s ≤ (Real.log lam - 1 + lam⁻¹ * Real.exp (h s)) * ρ s :=
          mul_le_mul_of_nonneg_right h2 (hρ0 s)
      _ = (Real.log lam - 1) * ρ s + lam⁻¹ * (Real.exp (h s) * ρ s) := by ring
  have i1 : IntervalIntegrable (fun s => h s * ρ s) volume x ℓ := hhρ.intervalIntegrable
  have i2 : IntervalIntegrable (fun s => (Real.log lam - 1) * ρ s) volume x ℓ :=
    (hρ.const_mul _).intervalIntegrable
  have i3 : IntervalIntegrable (fun s => lam⁻¹ * (Real.exp (h s) * ρ s)) volume x ℓ :=
    (hexp.const_mul _).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on hxℓ i1 (i2.add i3) (fun s _ => hpt s)
  rw [intervalIntegral.integral_add i2 i3, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← hTdef] at hmono
  have h4 : ∫ s in x..ℓ, Real.exp (h s) * ρ s ≤ K := by
    rw [intervalIntegral.integral_of_le hxℓ]
    exact (setIntegral_le_integral hexp
      (ae_of_all _ fun s => mul_nonneg (Real.exp_pos _).le (hρ0 s))).trans hK
  have h5 : lam⁻¹ * (∫ s in x..ℓ, Real.exp (h s) * ρ s) ≤ T := by
    have e : lam⁻¹ * K = T := by
      rw [hlam]
      field_simp
    calc lam⁻¹ * (∫ s in x..ℓ, Real.exp (h s) * ρ s) ≤ lam⁻¹ * K :=
          mul_le_mul_of_nonneg_left h4 (inv_pos.mpr hlampos).le
      _ = T := e
  rw [← hlam]
  nlinarith

/-- The Hardy inequality on the half-interval `(0, ℓ)` for the measure `h ρ`. -/
theorem half_line_bound {ℓ B K : ℝ} (hℓ : 0 < ℓ) (hK0 : 0 < K) (hB0 : 0 ≤ B)
    {ρ a ψ dψ h E : ℝ → ℝ}
    (hρc : ContinuousOn ρ (Set.Ioo (-ℓ) ℓ)) (hρpos : ∀ s ∈ Set.Ioo (-ℓ) ℓ, 0 < ρ s)
    (hρ0 : ∀ s, 0 ≤ ρ s) (hρ : Integrable ρ)
    (hac : ContinuousOn a (Set.Ioo (-ℓ) ℓ)) (hapos : ∀ s ∈ Set.Ioo (-ℓ) ℓ, 0 < a s)
    (hψ : ∀ s ∈ Set.Ioo (-ℓ) ℓ, HasDerivAt ψ (dψ s) s)
    (hdψ : ContinuousOn dψ (Set.Ioo (-ℓ) ℓ)) (hψ0 : ψ 0 = 0)
    (hhc : ContinuousOn h (Set.Ioo (-ℓ) ℓ)) (hh0 : ∀ s, 0 ≤ h s)
    (hhρ : Integrable (fun s => h s * ρ s))
    (hexp : Integrable (fun s => Real.exp (h s) * ρ s)) (hK : ∫ s, Real.exp (h s) * ρ s ≤ K)
    (hBx : ∀ x ∈ Set.Ioo 0 ℓ, (∫ s in x..ℓ, ρ s) * Real.log (K / ∫ s in x..ℓ, ρ s) *
        (∫ s in (0 : ℝ)..x, 1 / (a s * ρ s)) ≤ B)
    (hE : Integrable E) (hE0 : ∀ s, 0 ≤ E s)
    (hEeq : ∀ s ∈ Set.Ioo (-ℓ) ℓ, E s = dψ s ^ 2 * (a s * ρ s))
    (hF : Integrable (fun s => ψ s ^ 2 * (h s * ρ s))) :
    ∫ s in (0 : ℝ)..ℓ, ψ s ^ 2 * (h s * ρ s) ≤ 4 * B * ∫ s in (0 : ℝ)..ℓ, E s := by
  have key : ∀ L ∈ Set.Ioo 0 ℓ,
      ∫ s in (0 : ℝ)..L, ψ s ^ 2 * (h s * ρ s) ≤ 4 * B * ∫ s in (0 : ℝ)..ℓ, E s := by
    intro L hL
    have hTail : ∀ x : ℝ, (∫ s in (0 : ℝ)..ℓ, h s * ρ s) - ∫ s in (0 : ℝ)..x, h s * ρ s =
        ∫ s in x..ℓ, h s * ρ s := fun x =>
      intervalIntegral.integral_interval_sub_left hhρ.intervalIntegrable hhρ.intervalIntegrable
    have h1 := hardy (c := -ℓ) (ℓ := ℓ) (L := L) (B := B)
      (Tt := ∫ s in (0 : ℝ)..ℓ, h s * ρ s) (by linarith) hL.1 hL.2
      (n := fun s => h s * ρ s) (w := fun s => a s * ρ s) (ψ := ψ) (dψ := dψ)
      (hhc.mul hρc) (hac.mul hρc) hdψ hψ hψ0
      (fun x _ => mul_nonneg (hh0 x) (hρ0 x)) (fun x hx => mul_pos (hapos x hx) (hρpos x hx))
      (fun x hx => by
        rw [hTail x]
        exact intervalIntegral.integral_nonneg (hx.2.trans hL.2.le)
          (fun s _ => mul_nonneg (hh0 s) (hρ0 s)))
      (fun x hx => by
        rw [hTail x]
        rcases hx.1.eq_or_lt with h0 | h0
        · rw [← h0, intervalIntegral.integral_same, zero_mul]
          exact hB0
        · have hxm : x ∈ Set.Ioo 0 ℓ := ⟨h0, lt_of_le_of_lt hx.2 hL.2⟩
          have hTpos : 0 < ∫ s in x..ℓ, ρ s :=
            intervalIntegral.intervalIntegral_pos_of_pos_on hρ.intervalIntegrable
              (fun s hs => hρpos s ⟨by linarith [hs.1], hs.2⟩) hxm.2
          have h2 := tail_log_bound hxm.2.le hρ0 hρ hhρ hexp hK hTpos hK0
          have hN : 0 ≤ ∫ s in (0 : ℝ)..x, 1 / (a s * ρ s) :=
            intervalIntegral.integral_nonneg h0.le (fun s hs =>
              (div_pos one_pos (mul_pos
                (hapos s ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hxm.2⟩)
                (hρpos s ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hxm.2⟩))).le)
          have h3 := hBx x hxm
          calc (∫ s in (0 : ℝ)..x, 1 / (a s * ρ s)) * ∫ s in x..ℓ, h s * ρ s
              ≤ (∫ s in (0 : ℝ)..x, 1 / (a s * ρ s)) *
                  ((∫ s in x..ℓ, ρ s) * Real.log (K / ∫ s in x..ℓ, ρ s)) :=
                mul_le_mul_of_nonneg_left h2 hN
            _ = (∫ s in x..ℓ, ρ s) * Real.log (K / ∫ s in x..ℓ, ρ s) *
                  (∫ s in (0 : ℝ)..x, 1 / (a s * ρ s)) := by ring
            _ ≤ B := h3)
    have e1 : ∫ s in (0 : ℝ)..L, dψ s ^ 2 * (a s * ρ s) = ∫ s in (0 : ℝ)..L, E s := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [Set.uIcc_of_le hL.1.le] at hs
      exact (hEeq s ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hL.2⟩).symm
    have e2 : ∫ s in (0 : ℝ)..L, E s ≤ ∫ s in (0 : ℝ)..ℓ, E s := by
      have h3 := intervalIntegral.integral_add_adjacent_intervals
        (hE.intervalIntegrable (a := 0) (b := L)) (hE.intervalIntegrable (a := L) (b := ℓ))
      have h4 : 0 ≤ ∫ s in L..ℓ, E s :=
        intervalIntegral.integral_nonneg hL.2.le (fun s _ => hE0 s)
      linarith
    have h5 : ∫ s in (0 : ℝ)..L, ψ s ^ 2 * (h s * ρ s) ≤
        4 * B * ∫ s in (0 : ℝ)..L, dψ s ^ 2 * (a s * ρ s) := h1
    rw [e1] at h5
    have h6 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 4 * B)
    linarith
  have hcont : Continuous (fun L => ∫ s in (0 : ℝ)..L, ψ s ^ 2 * (h s * ρ s)) :=
    intervalIntegral.continuous_primitive (fun _ _ => hF.intervalIntegrable) 0
  have htend : Filter.Tendsto (fun L => ∫ s in (0 : ℝ)..L, ψ s ^ 2 * (h s * ρ s)) (𝓝[<] ℓ)
      (𝓝 (∫ s in (0 : ℝ)..ℓ, ψ s ^ 2 * (h s * ρ s))) :=
    (hcont.tendsto ℓ).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT hℓ] with L hL using key L hL

/-- A weighted log-Sobolev inequality on `(-ℓ, ℓ)` for an even density `ρ` and an even weight
`a`, under the Hardy-type condition `T(x) log(K/T(x)) J(x) ≤ B`, where `T(x) = ∫_x^ℓ ρ` and
`J(x) = ∫_0^x 1/(aρ)`. -/
theorem lsi_one_dim {ℓ B : ℝ} (hℓ : 0 < ℓ) (hB0 : 0 ≤ B) {ρ a G dG E : ℝ → ℝ}
    (hρm : Measurable ρ) (hρc : ContinuousOn ρ (Set.Ioo (-ℓ) ℓ))
    (hρpos : ∀ s ∈ Set.Ioo (-ℓ) ℓ, 0 < ρ s) (hρout : ∀ s, s ∉ Set.Ioo (-ℓ) ℓ → ρ s = 0)
    (hρeven : ∀ s, ρ (-s) = ρ s) (hρ : Integrable ρ) (hρ1 : ∫ s, ρ s = 1)
    (hac : ContinuousOn a (Set.Ioo (-ℓ) ℓ)) (hapos : ∀ s ∈ Set.Ioo (-ℓ) ℓ, 0 < a s)
    (haeven : ∀ s, a (-s) = a s)
    (hBx : ∀ x ∈ Set.Ioo 0 ℓ,
      (∫ s in x..ℓ, ρ s) * Real.log ((1 + Real.exp 5) / ∫ s in x..ℓ, ρ s) *
        (∫ s in (0 : ℝ)..x, 1 / (a s * ρ s)) ≤ B)
    (hG : BM G) (hGd : ∀ s ∈ Set.Ioo (-ℓ) ℓ, HasDerivAt G (dG s) s)
    (hdG : ContinuousOn dG (Set.Ioo (-ℓ) ℓ))
    (hE : Integrable E) (hE0 : ∀ s, 0 ≤ E s)
    (hEeq : ∀ s ∈ Set.Ioo (-ℓ) ℓ, E s = dG s ^ 2 * (a s * ρ s)) :
    Ent (volume.withDensity (fun s => ENNReal.ofReal (ρ s))) (fun s => G s ^ 2) ≤
      4 * B * ∫ s, E s := by
  have hρ0 : ∀ s, 0 ≤ ρ s := fun s => by
    by_cases hs : s ∈ Set.Ioo (-ℓ) ℓ
    · exact (hρpos s hs).le
    · rw [hρout s hs]
  obtain ⟨μ, hμdef⟩ : ∃ μ : Measure ℝ, μ = volume.withDensity (fun s => ENNReal.ofReal (ρ s)) :=
    ⟨_, rfl⟩
  rw [← hμdef]
  have hμ : ∀ F : ℝ → ℝ, ∫ s, F s ∂μ = ∫ s, F s * ρ s := fun F => by
    rw [hμdef]
    exact integral_withDensity_ofReal hρm hρ0 F
  have hprob : IsProbabilityMeasure μ := by
    constructor
    rw [hμdef, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hρ (ae_of_all _ hρ0), hρ1, ENNReal.ofReal_one]
  have hI0 : 0 ≤ ∫ s, E s := integral_nonneg hE0
  have hK0 : (0 : ℝ) < 1 + Real.exp 5 := by positivity
  have hneg_mem : ∀ s ∈ Set.Ioo (-ℓ) ℓ, -s ∈ Set.Ioo (-ℓ) ℓ := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = G 0 := ⟨_, rfl⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : ℝ → ℝ, ψ = fun s => G s - c := ⟨_, rfl⟩
  have hψs : ∀ s, ψ s = G s - c := fun s => by rw [hψdef]
  have hψB : BM ψ := by
    rw [hψdef]
    exact hG.sub (BM.const c)
  have hψ2 : BM (fun s => ψ s ^ 2) := hψB.sq
  have hψ0 : ψ 0 = 0 := by rw [hψs, hcdef, sub_self]
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = ∫ s, ψ s ^ 2 ∂μ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by
    rw [hmdef]
    exact integral_nonneg fun s => sq_nonneg _
  have hRoth : Ent μ (fun s => G s ^ 2) ≤ Ent μ (fun s => ψ s ^ 2) + 5 * m := by
    have h := Ent_shift_le (μ := μ) hψB c
    have e : (fun s => (ψ s + c) ^ 2) = fun s => G s ^ 2 := by
      funext s
      rw [hψs, sub_add_cancel]
    rwa [e, ← hmdef] at h
  rcases hm0.eq_or_lt with hmz | hmpos
  · have h1 := Ent_eq_zero_of_integral_eq_zero (μ := μ) hψ2 (fun s => sq_nonneg _)
      (by rw [← hmdef, ← hmz])
    have h2 : 0 ≤ 4 * B * ∫ s, E s := by positivity
    rw [h1, ← hmz] at hRoth
    linarith
  -- the function `h`
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ → ℝ,
      φ = fun v => Real.log (max (Real.exp 5 / m * v) 1) := ⟨_, rfl⟩
  have hφc : Continuous φ := by
    rw [hφdef]
    refine Real.continuousOn_log.comp_continuous
      ((continuous_const.mul continuous_id).max continuous_const) (fun v => ?_)
    exact Set.mem_compl_singleton_iff.mpr (lt_of_lt_of_le one_pos (le_max_right _ _)).ne'
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ → ℝ, h = fun s => φ (ψ s ^ 2) := ⟨_, rfl⟩
  have hhs : ∀ s, h s = Real.log (max (Real.exp 5 / m * ψ s ^ 2) 1) := fun s => by
    rw [hhdef, hφdef]
  have hhB : BM h := by
    rw [hhdef]
    exact hψ2.comp hφc
  have hh0 : ∀ s, 0 ≤ h s := fun s => by
    rw [hhs]
    exact Real.log_nonneg (le_max_right _ _)
  have hψd : ∀ s ∈ Set.Ioo (-ℓ) ℓ, HasDerivAt ψ (dG s) s := fun s hs => by
    rw [hψdef]
    exact (hGd s hs).sub_const c
  have hψc : ContinuousOn ψ (Set.Ioo (-ℓ) ℓ) := fun s hs =>
    (hψd s hs).continuousAt.continuousWithinAt
  have hhc : ContinuousOn h (Set.Ioo (-ℓ) ℓ) := by
    rw [hhdef]
    exact hφc.comp_continuousOn (hψc.pow 2)
  have hexp_le : ∀ s, Real.exp (h s) ≤ 1 + Real.exp 5 / m * ψ s ^ 2 := by
    intro s
    have hpos : 0 < max (Real.exp 5 / m * ψ s ^ 2) 1 :=
      lt_of_lt_of_le one_pos (le_max_right _ _)
    rw [hhs, Real.exp_log hpos]
    have h1 : 0 ≤ Real.exp 5 / m * ψ s ^ 2 := by positivity
    exact max_le (by linarith) (by linarith)
  have hexpB : BM (fun s => Real.exp (h s)) := hhB.comp Real.continuous_exp
  have hK : ∫ s, Real.exp (h s) * ρ s ≤ 1 + Real.exp 5 := by
    rw [← hμ (fun s => Real.exp (h s))]
    have hb : BM (fun s => 1 + Real.exp 5 / m * ψ s ^ 2) :=
      (BM.const 1).add (hψ2.const_mul (Real.exp 5 / m))
    have h1 := integral_mono (hexpB.integrable μ) (hb.integrable μ) hexp_le
    have h2 : ∫ s, (1 + Real.exp 5 / m * ψ s ^ 2) ∂μ = 1 + Real.exp 5 := by
      rw [integral_add (integrable_const 1) ((hψ2.const_mul _).integrable μ), integral_const,
        integral_const_mul, probReal_univ, one_smul, ← hmdef]
      field_simp
    linarith
  -- the variational step
  have hstepb : Ent μ (fun s => ψ s ^ 2) + 5 * m ≤ ∫ s, ψ s ^ 2 * h s ∂μ := by
    have hpt : ∀ s, ψ s ^ 2 * Real.log (ψ s ^ 2) - Real.log m * ψ s ^ 2 + 5 * ψ s ^ 2 ≤
        ψ s ^ 2 * h s := by
      intro s
      rcases eq_or_ne (ψ s) 0 with h0 | h0
      · rw [h0]
        simp
      · have hp : 0 < ψ s ^ 2 := by positivity
        have h1 : Real.log (Real.exp 5 / m * ψ s ^ 2) ≤ h s := by
          rw [hhs]
          exact Real.log_le_log (by positivity) (le_max_left _ _)
        rw [Real.log_mul (by positivity) hp.ne', Real.log_div (Real.exp_pos 5).ne' hmpos.ne',
          Real.log_exp] at h1
        nlinarith [mul_le_mul_of_nonneg_left h1 hp.le]
    have i1 := hψ2.mul_log.integrable μ
    have i2 : Integrable (fun s => Real.log m * ψ s ^ 2) μ := (hψ2.integrable μ).const_mul _
    have i3 : Integrable (fun s => 5 * ψ s ^ 2) μ := (hψ2.integrable μ).const_mul _
    have i12 : Integrable
        (fun s => ψ s ^ 2 * Real.log (ψ s ^ 2) - Real.log m * ψ s ^ 2) μ := i1.sub i2
    have i123 : Integrable
        (fun s => ψ s ^ 2 * Real.log (ψ s ^ 2) - Real.log m * ψ s ^ 2 + 5 * ψ s ^ 2) μ :=
      i12.add i3
    have hmono := integral_mono i123 ((hψ2.mul hhB).integrable μ) hpt
    rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      ← hmdef] at hmono
    unfold Ent
    rw [← hmdef]
    linarith
  -- splitting into the two half-lines
  have hFint : Integrable (fun s => ψ s ^ 2 * (h s * ρ s)) := by
    refine ((hψ2.mul hhB).mul_integrable hρ).congr (ae_of_all _ fun s => ?_)
    ring
  have hsplit : ∫ s, ψ s ^ 2 * h s ∂μ =
      (∫ s in (0 : ℝ)..ℓ, ψ (-s) ^ 2 * (h (-s) * ρ s)) +
        ∫ s in (0 : ℝ)..ℓ, ψ s ^ 2 * (h s * ρ s) := by
    rw [hμ]
    have e1 : ∫ s, ψ s ^ 2 * h s * ρ s = ∫ s in (-ℓ)..ℓ, ψ s ^ 2 * (h s * ρ s) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine integral_congr_ae (ae_of_all _ fun s => ?_)
        ring
      · intro s hs
        rw [hρout s (fun hs' => hs ⟨hs'.1, hs'.2.le⟩)]
        ring
    rw [e1, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      hFint.intervalIntegrable hFint.intervalIntegrable]
    congr 1
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := ℓ)
      (fun s => ψ s ^ 2 * (h s * ρ s))
    rw [neg_zero] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr (fun s _ => ?_)
    simp only [hρeven]
  have hpos := half_line_bound hℓ hK0 hB0 hρc hρpos hρ0 hρ hac hapos hψd hdG hψ0 hhc hh0
    (hhB.mul_integrable hρ) (hexpB.mul_integrable hρ) hK hBx hE hE0 hEeq hFint
  -- the reflected half
  have hψdn : ∀ s ∈ Set.Ioo (-ℓ) ℓ, HasDerivAt (fun s => ψ (-s)) (-dG (-s)) s := by
    intro s hs
    have h1 := (hψd (-s) (hneg_mem s hs)).comp s (hasDerivAt_neg s)
    refine h1.congr_deriv ?_
    ring
  have hdGn : ContinuousOn (fun s => -dG (-s)) (Set.Ioo (-ℓ) ℓ) :=
    (hdG.comp continuous_neg.continuousOn hneg_mem).neg
  have hhcn : ContinuousOn (fun s => h (-s)) (Set.Ioo (-ℓ) ℓ) :=
    hhc.comp continuous_neg.continuousOn hneg_mem
  have hhρn : Integrable (fun s => h (-s) * ρ s) := by
    refine ((hhB.mul_integrable hρ).comp_neg).congr (ae_of_all _ fun s => ?_)
    simp only [hρeven]
  have hexpn : Integrable (fun s => Real.exp (h (-s)) * ρ s) := by
    refine ((hexpB.mul_integrable hρ).comp_neg).congr (ae_of_all _ fun s => ?_)
    simp only [hρeven]
  have hKn : ∫ s, Real.exp (h (-s)) * ρ s ≤ 1 + Real.exp 5 := by
    have e : ∫ s, Real.exp (h (-s)) * ρ s = ∫ s, Real.exp (h s) * ρ s := by
      rw [← integral_neg_eq_self (fun s => Real.exp (h s) * ρ s) volume]
      refine integral_congr_ae (ae_of_all _ fun s => ?_)
      simp only [hρeven]
    rw [e]
    exact hK
  have hEn : Integrable (fun s => E (-s)) := hE.comp_neg
  have hEeqn : ∀ s ∈ Set.Ioo (-ℓ) ℓ, E (-s) = (-dG (-s)) ^ 2 * (a s * ρ s) := by
    intro s hs
    rw [hEeq (-s) (hneg_mem s hs), haeven, hρeven, neg_sq]
  have hFn : Integrable (fun s => ψ (-s) ^ 2 * (h (-s) * ρ s)) := by
    refine (hFint.comp_neg).congr (ae_of_all _ fun s => ?_)
    simp only [hρeven]
  have hneg := half_line_bound hℓ hK0 hB0 hρc hρpos hρ0 hρ hac hapos hψdn hdGn
    (by simp only [neg_zero]; exact hψ0) hhcn (fun s => hh0 (-s)) hhρn hexpn hKn hBx hEn
    (fun s => hE0 (-s)) hEeqn hFn
  -- conclusion
  have hEsum : (∫ s in (0 : ℝ)..ℓ, E (-s)) + ∫ s in (0 : ℝ)..ℓ, E s ≤ ∫ s, E s := by
    have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := ℓ) E
    rw [neg_zero] at h1
    rw [h1, intervalIntegral.integral_add_adjacent_intervals hE.intervalIntegrable
      hE.intervalIntegrable, intervalIntegral.integral_of_le (by linarith)]
    exact setIntegral_le_integral hE (ae_of_all _ hE0)
  have h7 := mul_le_mul_of_nonneg_left hEsum (by positivity : (0 : ℝ) ≤ 4 * B)
  linarith

end OneDim

/-! ### A smooth radial cutoff -/

section Cutoff

theorem deriv_smoothTransition_of_neg {s : ℝ} (hs : s < 0) :
    deriv Real.smoothTransition s = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hs] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  rw [h.deriv_eq, deriv_const]

theorem deriv_smoothTransition_of_one_lt {s : ℝ} (hs : 1 < s) :
    deriv Real.smoothTransition s = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  rw [h.deriv_eq, deriv_const]

theorem contDiff_smoothTransition : ContDiff ℝ ∞ Real.smoothTransition :=
  Real.smoothTransition.contDiff

theorem exists_deriv_smoothTransition_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ K := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    contDiff_smoothTransition.continuous_deriv (by simp)
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun s => ?_⟩
  by_cases h0 : s < 0
  · rw [deriv_smoothTransition_of_neg h0, abs_zero]
    exact le_max_right _ _
  by_cases h1 : 1 < s
  · rw [deriv_smoothTransition_of_one_lt h1, abs_zero]
    exact le_max_right _ _
  · have h := hK s ⟨not_lt.mp h0, not_lt.mp h1⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)

/-- A smooth cutoff of the half-line: `0` on `[0, ρ₀/2]` and `1` on `[ρ₀, ∞)`. -/
noncomputable def zet (ρ₀ r : ℝ) : ℝ := Real.smoothTransition (2 * r / ρ₀ - 1)

/-- The derivative of the cutoff. -/
noncomputable def dzet (ρ₀ r : ℝ) : ℝ :=
  deriv Real.smoothTransition (2 * r / ρ₀ - 1) * (2 / ρ₀)

theorem zet_nonneg (ρ₀ r : ℝ) : 0 ≤ zet ρ₀ r := Real.smoothTransition.nonneg _

theorem zet_le_one (ρ₀ r : ℝ) : zet ρ₀ r ≤ 1 := Real.smoothTransition.le_one _

theorem zet_eq_zero {ρ₀ r : ℝ} (hρ : 0 < ρ₀) (hr : r ≤ ρ₀ / 2) : zet ρ₀ r = 0 := by
  unfold zet
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h : 2 * r / ρ₀ ≤ 1 := by
    rw [div_le_one hρ]
    linarith
  linarith

theorem zet_eq_one {ρ₀ r : ℝ} (hρ : 0 < ρ₀) (hr : ρ₀ ≤ r) : zet ρ₀ r = 1 := by
  unfold zet
  refine Real.smoothTransition.one_of_one_le ?_
  have h : 2 ≤ 2 * r / ρ₀ := by
    rw [le_div_iff₀ hρ]
    linarith
  linarith

theorem hasDerivAt_zet (ρ₀ r : ℝ) : HasDerivAt (zet ρ₀) (dzet ρ₀ r) r := by
  have h1 : HasDerivAt (fun r : ℝ => 2 * r / ρ₀ - 1) (2 / ρ₀) r := by
    have h := (((hasDerivAt_id r).const_mul 2).div_const ρ₀).sub_const 1
    simpa using h
  have h2 : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition (2 * r / ρ₀ - 1)) (2 * r / ρ₀ - 1) :=
    (contDiff_smoothTransition.differentiable (by simp) _).hasDerivAt
  exact h2.comp r h1

theorem contDiff_zet (ρ₀ : ℝ) : ContDiff ℝ 1 (zet ρ₀) := by
  have h1 : ContDiff ℝ 1 (fun r : ℝ => 2 * r / ρ₀ - 1) := by fun_prop
  exact (contDiff_smoothTransition.of_le (by simp)).comp h1

theorem abs_dzet_le {K : ℝ} (hK : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ K) {ρ₀ : ℝ}
    (hρ : 0 < ρ₀) (r : ℝ) : |dzet ρ₀ r| ≤ 2 * K / ρ₀ := by
  unfold dzet
  rw [abs_mul, abs_of_pos (div_pos two_pos hρ)]
  calc |deriv Real.smoothTransition (2 * r / ρ₀ - 1)| * (2 / ρ₀) ≤ K * (2 / ρ₀) :=
        mul_le_mul_of_nonneg_right (hK _) (div_pos two_pos hρ).le
    _ = 2 * K / ρ₀ := by ring

theorem BM_zet_sq (ρ₀ : ℝ) : BM (fun r : ℝ => zet ρ₀ r ^ 2) :=
  ⟨((contDiff_zet ρ₀).continuous.measurable).pow_const 2, 1, fun r => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (zet_nonneg _ _) (zet_le_one _ _)⟩

theorem zet_mul_inv_sq_le {ρ₀ r : ℝ} (hρ : 0 < ρ₀) (hr : 0 < r) :
    (zet ρ₀ r * r⁻¹) ^ 2 ≤ 4 / ρ₀ ^ 2 := by
  by_cases h : r ≤ ρ₀ / 2
  · rw [zet_eq_zero hρ h, zero_mul]
    have : (0 : ℝ) ≤ 4 / ρ₀ ^ 2 := by positivity
    simpa using this
  · have h' : ρ₀ / 2 ≤ r := (not_le.mp h).le
    have h1 : r⁻¹ ≤ 2 / ρ₀ := by
      have h2 := one_div_le_one_div_of_le (by positivity : 0 < ρ₀ / 2) h'
      have e : 1 / (ρ₀ / 2) = 2 / ρ₀ := by field_simp
      rw [e, one_div] at h2
      exact h2
    have h3 : zet ρ₀ r * r⁻¹ ≤ 2 / ρ₀ :=
      (mul_le_of_le_one_left (inv_pos.mpr hr).le (zet_le_one _ _)).trans h1
    have h4 : 0 ≤ zet ρ₀ r * r⁻¹ := mul_nonneg (zet_nonneg _ _) (inv_pos.mpr hr).le
    calc (zet ρ₀ r * r⁻¹) ^ 2 ≤ (2 / ρ₀) ^ 2 := pow_le_pow_left₀ h4 h3 2
      _ = 4 / ρ₀ ^ 2 := by ring

end Cutoff

/-! ### Concentration of the radius under `γ₀` -/

section Chernoff

theorem integral_exp_neg_sq (d : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ x : Point d, Real.exp (-b * ‖x‖ ^ 2) = (Real.pi / b) ^ ((d : ℝ) / 2) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]

theorem measurable_gibbsDensity_baseB (d : ℕ) : Measurable (gibbsDensity (baseB d)) := by
  unfold gibbsDensity baseB
  exact (Real.measurable_exp.comp ((measurable_norm.pow_const 2).const_mul _).neg).ennreal_ofReal

/-- Integration against `γ_0` in terms of Lebesgue measure. -/
theorem lintegral_gamma0 {d : ℕ} {f : Point d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂gamma0 d =
      (partition (baseB d))⁻¹ * ∫⁻ x, gibbsDensity (baseB d) x * f x := by
  unfold gamma0 gibbs
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gibbsDensity_baseB d) hf]
  rfl

/-- The moment generating function of `‖x‖²` under `γ_0 = N(0, (2/3) I_d)`. -/
theorem lintegral_exp_sq_gamma0 (d : ℕ) {c : ℝ} (hc : c < 3 / 4) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * ‖x‖ ^ 2)) ∂gamma0 d =
      ENNReal.ofReal (((3 / 4) / (3 / 4 - c)) ^ ((d : ℝ) / 2)) := by
  have hb : 0 < 3 / 4 - c := by linarith
  have hm : Measurable (fun x : Point d => ENNReal.ofReal (Real.exp (c * ‖x‖ ^ 2))) :=
    (Real.measurable_exp.comp ((measurable_norm.pow_const 2).const_mul _)).ennreal_ofReal
  have h1 : ∀ x : Point d,
      gibbsDensity (baseB d) x * ENNReal.ofReal (Real.exp (c * ‖x‖ ^ 2)) =
        ENNReal.ofReal (Real.exp (-(3 / 4 - c) * ‖x‖ ^ 2)) := by
    intro x
    unfold gibbsDensity baseB
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have hp1 : (0 : ℝ) < (Real.pi / (3 / 4)) ^ ((d : ℝ) / 2) := by positivity
  rw [lintegral_gamma0 hm, partition_baseB, finrank_euclideanSpace_fin]
  simp_rw [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_sq d hb)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le), integral_exp_neg_sq d hb,
    ← ENNReal.ofReal_inv_of_pos hp1, ← ENNReal.ofReal_mul (inv_pos.mpr hp1).le]
  congr 1
  rw [← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

/-- Chernoff's bound for `‖x‖²` under `γ_0`. -/
theorem gamma0_chernoff (d : ℕ) {c : ℝ} (hc : c < 3 / 4) (e : ℝ) :
    gamma0 d {x | 0 ≤ c * ‖x‖ ^ 2 + e} ≤
      ENNReal.ofReal (Real.exp e * ((3 / 4) / (3 / 4 - c)) ^ ((d : ℝ) / 2)) := by
  have hS : MeasurableSet {x : Point d | 0 ≤ c * ‖x‖ ^ 2 + e} :=
    measurableSet_le measurable_const (((measurable_norm.pow_const 2).const_mul c).add_const e)
  calc gamma0 d {x | 0 ≤ c * ‖x‖ ^ 2 + e}
      = ∫⁻ x, ({x : Point d | 0 ≤ c * ‖x‖ ^ 2 + e}).indicator 1 x ∂gamma0 d :=
        (lintegral_indicator_one hS).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp e) * ENNReal.ofReal (Real.exp (c * ‖x‖ ^ 2))
          ∂gamma0 d := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ {x : Point d | 0 ≤ c * ‖x‖ ^ 2 + e}
        · have hx' : 0 ≤ c * ‖x‖ ^ 2 + e := hx
          rw [Set.indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
            ← Real.exp_add, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by linarith))
        · rw [Set.indicator_of_notMem hx]
          exact zero_le
    _ = ENNReal.ofReal (Real.exp e) * ∫⁻ x, ENNReal.ofReal (Real.exp (c * ‖x‖ ^ 2)) ∂gamma0 d :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp e * ((3 / 4) / (3 / 4 - c)) ^ ((d : ℝ) / 2)) := by
        rw [lintegral_exp_sq_gamma0 d hc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem rpow_half_le_exp {r κ : ℝ} (hr : 0 ≤ r) (h : r ≤ Real.exp κ) (d : ℕ) :
    r ^ ((d : ℝ) / 2) ≤ Real.exp (κ * ((d : ℝ) / 2)) := by
  rw [Real.exp_mul]
  exact Real.rpow_le_rpow hr h (by positivity)

theorem gamma0_small_ball {n : ℕ} (hn : 16 ≤ n) :
    (gamma0 n).real {x : Point n | 0 ≤ -(3 / 4 : ℝ) * ‖x‖ ^ 2 + 3 * (n : ℝ) / 16} ≤ 1 / 2 := by
  have h := gamma0_chernoff n (c := -(3 / 4 : ℝ)) (by norm_num) (3 * (n : ℝ) / 16)
  have hr : (3 / 4 : ℝ) / (3 / 4 - -(3 / 4)) ≤ Real.exp (-(1 / 2)) := by
    have e : (3 / 4 : ℝ) / (3 / 4 - -(3 / 4)) = -(1 / 2) + 1 := by norm_num
    rw [e]
    exact Real.add_one_le_exp _
  have h2 := rpow_half_le_exp (by norm_num : (0 : ℝ) ≤ (3 / 4 : ℝ) / (3 / 4 - -(3 / 4))) hr n
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have h3 : Real.exp (3 * (n : ℝ) / 16) *
      ((3 / 4 : ℝ) / (3 / 4 - -(3 / 4))) ^ ((n : ℝ) / 2) ≤ 1 / 2 := by
    calc Real.exp (3 * (n : ℝ) / 16) * ((3 / 4 : ℝ) / (3 / 4 - -(3 / 4))) ^ ((n : ℝ) / 2)
        ≤ Real.exp (3 * (n : ℝ) / 16) * Real.exp (-(1 / 2) * ((n : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = Real.exp (-((n : ℝ) / 16)) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]
          exact one_div_le_one_div_of_le two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (h.trans (ENNReal.ofReal_le_ofReal h3))

/-- The cutoff at scale `√n / 2` keeps at least half of the Gaussian mass. -/
theorem A2_ge {n : ℕ} (hn : 16 ≤ n) :
    1 / 2 ≤ ∫ x, zet (Real.sqrt n / 2) ‖x‖ ^ 2 ∂(gamma0 n) := by
  have := gamma0_isProbabilityMeasure n
  obtain ⟨S, hS⟩ : ∃ S : Set (Point n),
      S = {x : Point n | 0 ≤ -(3 / 4 : ℝ) * ‖x‖ ^ 2 + 3 * (n : ℝ) / 16} := ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    rw [hS]
    exact measurableSet_le measurable_const
      (((measurable_norm.pow_const 2).const_mul _).add_const _)
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hρ : 0 < Real.sqrt n / 2 := by positivity
  have h3 : (Real.sqrt n / 2) ^ 2 = (n : ℝ) / 4 := by
    rw [div_pow, Real.sq_sqrt hn0.le]
    norm_num
  have hpt : ∀ x : Point n,
      Sᶜ.indicator (1 : Point n → ℝ) x ≤ zet (Real.sqrt n / 2) ‖x‖ ^ 2 := by
    intro x
    by_cases hx : x ∈ Sᶜ
    · rw [Set.indicator_of_mem hx, Pi.one_apply]
      have hx' : ¬ (0 ≤ -(3 / 4 : ℝ) * ‖x‖ ^ 2 + 3 * (n : ℝ) / 16) := by
        rw [hS] at hx
        exact hx
      have h1 : (n : ℝ) / 4 < ‖x‖ ^ 2 := by linarith [not_le.mp hx']
      have h2 : Real.sqrt n / 2 ≤ ‖x‖ := by
        by_contra hc
        have hc' : ‖x‖ ≤ Real.sqrt n / 2 := (not_le.mp hc).le
        have h4 := pow_le_pow_left₀ (norm_nonneg x) hc' 2
        rw [h3] at h4
        linarith
      rw [zet_eq_one hρ h2]
      norm_num
    · rw [Set.indicator_of_notMem hx]
      positivity
  have hB : BM (fun x : Point n => zet (Real.sqrt n / 2) ‖x‖ ^ 2) :=
    (BM_zet_sq _).comp_measurable measurable_norm
  have hi : Integrable (Sᶜ.indicator (1 : Point n → ℝ)) (gamma0 n) :=
    (integrable_const (1 : ℝ)).indicator hSm.compl
  have h1 := integral_mono hi (hB.integrable _) hpt
  rw [integral_indicator_one hSm.compl, probReal_compl_eq_one_sub hSm] at h1
  have h2 := gamma0_small_ball hn
  rw [← hS] at h2
  linarith

end Chernoff

/-! ### The tangential gradient -/

section TangentGrad

variable {d : ℕ} {f : Point d → ℝ}

/-- The radial derivative `∂_ρ f(x) = ∇f(x)·x/‖x‖`. -/
noncomputable def radD (f : Point d → ℝ) (x : Point d) : ℝ := ⟪gradient f x, x⟫ / ‖x‖

theorem measurable_radD (hf : ContDiff ℝ 1 f) : Measurable (radD f) :=
  ((continuous_gradient hf).measurable.inner measurable_id).div measurable_norm

theorem norm_tangentGrad_sq (f : Point d → ℝ) (x : Point d) :
    ‖tangentGrad f x‖ ^ 2 = ‖gradient f x‖ ^ 2 - radD f x ^ 2 := by
  unfold tangentGrad radD
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    ring

theorem inner_tangentGrad_self (f : Point d → ℝ) {e : Point d} (he : ‖e‖ = 1) :
    ⟪e, tangentGrad f e⟫ = 0 := by
  unfold tangentGrad
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
    real_inner_comm e (gradient f e)]
  ring

theorem norm_tangentGrad_le (f : Point d → ℝ) (x : Point d) :
    ‖tangentGrad f x‖ ^ 2 ≤ ‖gradient f x‖ ^ 2 := by
  rw [norm_tangentGrad_sq]
  nlinarith [sq_nonneg (radD f x)]

end TangentGrad

/-! ### Zero-homogeneous extensions times a radial cutoff -/

section Homogeneous

variable {n : ℕ}

/-- The radial projection `x ↦ x / ‖x‖`. -/
noncomputable def nu (x : Point n) : Point n := ‖x‖⁻¹ • x

theorem norm_nu {x : Point n} (hx : x ≠ 0) : ‖nu x‖ = 1 := by
  unfold nu
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem norm_nu_le (x : Point n) : ‖nu x‖ ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [nu]
  · exact (norm_nu hx).le

theorem measurable_nu : Measurable (nu : Point n → Point n) :=
  measurable_norm.inv.smul measurable_id

theorem nu_smul_sphere {r : ℝ} (hr : 0 < r) (θ : Sph n) : nu (r • (θ : Point n)) = θ := by
  unfold nu
  rw [norm_smul_sphere hr.le, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem hasFDerivAt_norm' {x : Point n} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Point n => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hn2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn
  have h1 : HasFDerivAt (fun y : Point n => Real.sqrt (‖y‖ ^ 2))
      ((1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt hn2
  have e1 : (fun y : Point n => Real.sqrt (‖y‖ ^ 2)) = fun y : Point n => ‖y‖ := by
    funext y
    rw [Real.sqrt_sq (norm_nonneg y)]
  have e2 : (1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x) = ‖x‖⁻¹ • innerSL ℝ x := by
    rw [Real.sqrt_sq (norm_nonneg x), two_nsmul, ← two_smul ℝ, smul_smul]
    congr 1
    field_simp
  rw [e1, e2] at h1
  exact h1

theorem hasFDerivAt_nu {x : Point n} (hx : x ≠ 0) :
    HasFDerivAt (nu : Point n → Point n)
      (‖x‖⁻¹ • ContinuousLinearMap.id ℝ (Point n) +
        ((-(‖x‖ ^ 2)⁻¹) • (‖x‖⁻¹ • innerSL ℝ x)).smulRight x) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h1 := (hasDerivAt_inv hn).comp_hasFDerivAt x (hasFDerivAt_norm' hx)
  exact h1.smul (hasFDerivAt_id x)

theorem hasGradientAt_Gf {f : Point n → ℝ} (hf : Differentiable ℝ f) (ρ₀ : ℝ) {x : Point n}
    (hx : x ≠ 0) :
    HasGradientAt (fun y : Point n => f (nu y) * zet ρ₀ ‖y‖)
      ((dzet ρ₀ ‖x‖ * f (nu x)) • nu x + (zet ρ₀ ‖x‖ * ‖x‖⁻¹) • tangentGrad f (nu x)) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h1 := (hf (nu x)).hasFDerivAt.comp x (hasFDerivAt_nu hx)
  have h2 := (hasDerivAt_zet ρ₀ ‖x‖).comp_hasFDerivAt x (hasFDerivAt_norm' hx)
  have h3 := h1.mul h2
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h3.congr_fderiv ?_
  ext v
  have e1 : ⟪nu x, v⟫ = ‖x‖⁻¹ * ⟪x, v⟫ := by
    unfold nu
    rw [real_inner_smul_left]
  have e2 : ‖nu x‖ = 1 := norm_nu hx
  have e4 : ⟪gradient f (nu x), nu x⟫ = ‖x‖⁻¹ * ⟪gradient f (nu x), x⟫ := by
    have he : nu x = ‖x‖⁻¹ • x := rfl
    nth_rewrite 2 [he]
    rw [real_inner_smul_right]
  have e3 : ⟪tangentGrad f (nu x), v⟫ =
      ⟪gradient f (nu x), v⟫ - ‖x‖⁻¹ * ⟪gradient f (nu x), x⟫ * (‖x‖⁻¹ * ⟪x, v⟫) := by
    unfold tangentGrad
    rw [inner_sub_left, real_inner_smul_left, e2, e1, e4]
    norm_num
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, map_add, map_smul, fderiv_eq_inner_gradient, e3, e1, Function.comp_apply]
  ring

theorem norm_gradient_Gf_sq {f : Point n → ℝ} (hf : Differentiable ℝ f) (ρ₀ : ℝ) {x : Point n}
    (hx : x ≠ 0) :
    ‖gradient (fun y : Point n => f (nu y) * zet ρ₀ ‖y‖) x‖ ^ 2 =
      (dzet ρ₀ ‖x‖ * f (nu x)) ^ 2 +
        (zet ρ₀ ‖x‖ * ‖x‖⁻¹) ^ 2 * ‖tangentGrad f (nu x)‖ ^ 2 := by
  rw [(hasGradientAt_Gf hf ρ₀ hx).gradient, norm_add_sq_real, norm_smul, norm_smul,
    norm_nu hx, real_inner_smul_left, real_inner_smul_right,
    inner_tangentGrad_self f (norm_nu hx), Real.norm_eq_abs, Real.norm_eq_abs, mul_one,
    mul_pow, sq_abs, sq_abs]
  ring

theorem Gf_eventually_zero (f : Point n → ℝ) {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    (fun y : Point n => f (nu y) * zet ρ₀ ‖y‖) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
  filter_upwards [Metric.ball_mem_nhds (0 : Point n) (half_pos hρ)] with y hy
  rw [mem_ball_zero_iff] at hy
  rw [zet_eq_zero hρ hy.le, mul_zero]

theorem contDiff_Gf {f : Point n → ℝ} (hf : ContDiff ℝ 1 f) {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    ContDiff ℝ 1 (fun y : Point n => f (nu y) * zet ρ₀ ‖y‖) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact contDiffAt_const.congr_of_eventuallyEq (Gf_eventually_zero f hρ)
  · have h1 : ContDiffAt ℝ 1 (nu : Point n → Point n) x :=
      ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
    have h2 : ContDiffAt ℝ 1 (fun y : Point n => zet ρ₀ ‖y‖) x :=
      (contDiff_zet ρ₀).contDiffAt.comp x (contDiffAt_norm ℝ hx)
    exact (hf.contDiffAt.comp x h1).mul h2

theorem gradient_Gf_zero (f : Point n → ℝ) {ρ₀ : ℝ} (hρ : 0 < ρ₀) :
    gradient (fun y : Point n => f (nu y) * zet ρ₀ ‖y‖) 0 = 0 := by
  unfold gradient
  rw [(Gf_eventually_zero f hρ).fderiv_eq]
  simp

end Homogeneous

/-! ### The log-Sobolev inequality for the uniform measure on the sphere -/

section SphereLSI

variable {n : ℕ}

theorem exists_bound_unitBall {g : Point n → ℝ} (hg : Continuous g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Point n, ‖y‖ ≤ 1 → |g y| ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : Point n) 1).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  have h := hC y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

theorem BM_comp_nu {g : Point n → ℝ} (hg : Continuous g) :
    BM (fun x : Point n => g (nu x)) := by
  obtain ⟨C, -, hC⟩ := exists_bound_unitBall hg
  exact ⟨hg.measurable.comp measurable_nu, C, fun x => hC _ (norm_nu_le x)⟩

theorem BM_sphere {g : Point n → ℝ} (hg : Continuous g) : BM (fun θ : Sph n => g θ) := by
  obtain ⟨C, -, hC⟩ := exists_bound_unitBall hg
  exact ⟨(hg.comp continuous_subtype_val).measurable, C,
    fun θ => hC _ (norm_eq_of_mem_sphere θ).le⟩

theorem measurable_tangentGrad_sq {f : Point n → ℝ} (hf : ContDiff ℝ 1 f) :
    Measurable (fun y : Point n => ‖tangentGrad f y‖ ^ 2) := by
  have h : (fun y : Point n => ‖tangentGrad f y‖ ^ 2) =
      fun y => ‖gradient f y‖ ^ 2 - radD f y ^ 2 := by
    funext y
    exact norm_tangentGrad_sq f y
  rw [h]
  exact ((continuous_gradient hf).measurable.norm.pow_const 2).sub
    ((measurable_radD hf).pow_const 2)

theorem exists_gradient_bound {f : Point n → ℝ} (hf : ContDiff ℝ 1 f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Point n, ‖y‖ ≤ 1 → ‖tangentGrad f y‖ ^ 2 ≤ C ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_unitBall (continuous_gradient hf).norm
  refine ⟨C, hC0, fun y hy => (norm_tangentGrad_le f y).trans ?_⟩
  have h := hC y hy
  rw [abs_of_nonneg (norm_nonneg _)] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

theorem BM_tangentGrad_nu {f : Point n → ℝ} (hf : ContDiff ℝ 1 f) :
    BM (fun x : Point n => ‖tangentGrad f (nu x)‖ ^ 2) := by
  obtain ⟨C, -, hC⟩ := exists_gradient_bound hf
  refine ⟨(measurable_tangentGrad_sq hf).comp measurable_nu, C ^ 2, fun x => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  exact hC _ (norm_nu_le x)

theorem BM_tangentGrad_sphere {f : Point n → ℝ} (hf : ContDiff ℝ 1 f) :
    BM (fun θ : Sph n => ‖tangentGrad f θ‖ ^ 2) := by
  obtain ⟨C, -, hC⟩ := exists_gradient_bound hf
  refine ⟨(measurable_tangentGrad_sq hf).comp measurable_subtype_coe, C ^ 2, fun θ => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  exact hC _ (norm_eq_of_mem_sphere θ).le

/-- Under `γ₀` the direction is uniform on the sphere. -/
theorem integral_gamma0_comp_nu (hn : 1 ≤ n) {k : Point n → ℝ}
    (hk : BM (fun x : Point n => k (nu x))) :
    ∫ x, k (nu x) ∂(gamma0 n) = ∫ θ : Sph n, k θ ∂(sphereUnif n) := by
  refine integral_gamma0_of_sphMean_const hn hk fun r hr => ?_
  unfold sphMean
  simp_rw [nu_smul_sphere hr]

/-- Under `γ₀` the direction and the radius are independent. -/
theorem integral_gamma0_prod (hn : 1 ≤ n) {k : Point n → ℝ} {ξ : ℝ → ℝ}
    (hk : BM (fun x : Point n => k (nu x))) (hξ : BM ξ) :
    ∫ x, k (nu x) * ξ ‖x‖ ∂(gamma0 n) =
      (∫ θ : Sph n, k θ ∂(sphereUnif n)) * ∫ x, ξ ‖x‖ ∂(gamma0 n) := by
  have hF : BM (fun x : Point n => k (nu x) * ξ ‖x‖) :=
    hk.mul (hξ.comp_measurable measurable_norm)
  rw [integral_gamma0_polar hn hF, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [gamma0_ae_ne_zero hn] with x hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  unfold sphMean
  simp_rw [nu_smul_sphere hr, norm_smul_sphere hr.le]
  rw [integral_mul_const]

theorem mul_log_mul (a b : ℝ) :
    a * b * Real.log (a * b) = a * Real.log a * b + a * (b * Real.log b) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  rw [Real.log_mul ha hb]
  ring

theorem BM_zet (ρ₀ : ℝ) : BM (zet ρ₀) :=
  ⟨(contDiff_zet ρ₀).continuous.measurable, 1, fun r => by
    rw [abs_of_nonneg (zet_nonneg _ _)]
    exact zet_le_one _ _⟩

theorem integral_Gf_sq (hn : 1 ≤ n) {f : Point n → ℝ} (hf : Continuous f) (ρ₀ : ℝ) :
    ∫ x, (f (nu x) * zet ρ₀ ‖x‖) ^ 2 ∂(gamma0 n) =
      (∫ θ : Sph n, f θ ^ 2 ∂(sphereUnif n)) * ∫ x, zet ρ₀ ‖x‖ ^ 2 ∂(gamma0 n) := by
  have h : ∫ x, f (nu x) ^ 2 * zet ρ₀ ‖x‖ ^ 2 ∂(gamma0 n) =
      (∫ θ : Sph n, f θ ^ 2 ∂(sphereUnif n)) * ∫ x, zet ρ₀ ‖x‖ ^ 2 ∂(gamma0 n) :=
    integral_gamma0_prod hn (k := fun y => f y ^ 2) (ξ := fun r => zet ρ₀ r ^ 2)
      (BM_comp_nu (hf.pow 2)) (BM_zet_sq ρ₀)
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show (f (nu x) * zet ρ₀ ‖x‖) ^ 2 = f (nu x) ^ 2 * zet ρ₀ ‖x‖ ^ 2
  ring

/-- The entropy of a product of a function of the direction and a function of the radius. -/
theorem Ent_Gf (hn : 1 ≤ n) {f : Point n → ℝ} (hf : Continuous f) (ρ₀ : ℝ) :
    Ent (gamma0 n) (fun x : Point n => (f (nu x) * zet ρ₀ ‖x‖) ^ 2) =
      (∫ x, zet ρ₀ ‖x‖ ^ 2 ∂(gamma0 n)) * Ent (sphereUnif n) (fun θ : Sph n => f θ ^ 2) +
        (∫ θ : Sph n, f θ ^ 2 ∂(sphereUnif n)) *
          Ent (gamma0 n) (fun x : Point n => zet ρ₀ ‖x‖ ^ 2) := by
  have := gamma0_isProbabilityMeasure n
  have hc1 : Continuous (fun y : Point n => f y ^ 2 * Real.log (f y ^ 2)) :=
    Real.continuous_mul_log.comp (hf.pow 2)
  have hk1 : BM (fun x : Point n => f (nu x) ^ 2 * Real.log (f (nu x) ^ 2)) := BM_comp_nu hc1
  have hk2 : BM (fun x : Point n => f (nu x) ^ 2) := BM_comp_nu (hf.pow 2)
  have hξ1 : BM (fun r : ℝ => zet ρ₀ r ^ 2) := BM_zet_sq ρ₀
  have hξ2 : BM (fun r : ℝ => zet ρ₀ r ^ 2 * Real.log (zet ρ₀ r ^ 2)) := hξ1.mul_log
  have p1 : ∫ x, f (nu x) ^ 2 * Real.log (f (nu x) ^ 2) * zet ρ₀ ‖x‖ ^ 2 ∂(gamma0 n) =
      (∫ θ : Sph n, f θ ^ 2 * Real.log (f θ ^ 2) ∂(sphereUnif n)) *
        ∫ x, zet ρ₀ ‖x‖ ^ 2 ∂(gamma0 n) :=
    integral_gamma0_prod hn (k := fun y => f y ^ 2 * Real.log (f y ^ 2))
      (ξ := fun r => zet ρ₀ r ^ 2) hk1 hξ1
  have p2 : ∫ x, f (nu x) ^ 2 * (zet ρ₀ ‖x‖ ^ 2 * Real.log (zet ρ₀ ‖x‖ ^ 2)) ∂(gamma0 n) =
      (∫ θ : Sph n, f θ ^ 2 ∂(sphereUnif n)) *
        ∫ x, zet ρ₀ ‖x‖ ^ 2 * Real.log (zet ρ₀ ‖x‖ ^ 2) ∂(gamma0 n) :=
    integral_gamma0_prod hn (k := fun y => f y ^ 2)
      (ξ := fun r => zet ρ₀ r ^ 2 * Real.log (zet ρ₀ r ^ 2)) hk2 hξ2
  have i1 : Integrable
      (fun x : Point n => f (nu x) ^ 2 * Real.log (f (nu x) ^ 2) * zet ρ₀ ‖x‖ ^ 2) (gamma0 n) :=
    (hk1.mul (hξ1.comp_measurable measurable_norm)).integrable _
  have i2 : Integrable
      (fun x : Point n => f (nu x) ^ 2 * (zet ρ₀ ‖x‖ ^ 2 * Real.log (zet ρ₀ ‖x‖ ^ 2)))
      (gamma0 n) :=
    (hk2.mul (hξ2.comp_measurable measurable_norm)).integrable _
  have h2 : ∫ x, (f (nu x) * zet ρ₀ ‖x‖) ^ 2 * Real.log ((f (nu x) * zet ρ₀ ‖x‖) ^ 2)
        ∂(gamma0 n) =
      (∫ θ : Sph n, f θ ^ 2 * Real.log (f θ ^ 2) ∂(sphereUnif n)) *
          (∫ x, zet ρ₀ ‖x‖ ^ 2 ∂(gamma0 n)) +
        (∫ θ : Sph n, f θ ^ 2 ∂(sphereUnif n)) *
          ∫ x, zet ρ₀ ‖x‖ ^ 2 * Real.log (zet ρ₀ ‖x‖ ^ 2) ∂(gamma0 n) := by
    rw [← p1, ← p2, ← integral_add i1 i2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show (f (nu x) * zet ρ₀ ‖x‖) ^ 2 * Real.log ((f (nu x) * zet ρ₀ ‖x‖) ^ 2) =
      f (nu x) ^ 2 * Real.log (f (nu x) ^ 2) * zet ρ₀ ‖x‖ ^ 2 +
        f (nu x) ^ 2 * (zet ρ₀ ‖x‖ ^ 2 * Real.log (zet ρ₀ ‖x‖ ^ 2))
    rw [mul_pow]
    exact mul_log_mul _ _
  have h1 := integral_Gf_sq hn hf ρ₀
  have h3 := mul_log_mul (∫ θ : Sph n, f θ ^ 2 ∂(sphereUnif n))
    (∫ x, zet ρ₀ ‖x‖ ^ 2 ∂(gamma0 n))
  unfold Ent
  rw [h1, h2, h3]
  ring

theorem norm_gradient_Gf_sq_le {f : Point n → ℝ} (hf : Differentiable ℝ f) {ρ₀ L : ℝ}
    (hρ : 0 < ρ₀) (hL : ∀ r : ℝ, |dzet ρ₀ r| ≤ L) (x : Point n) :
    ‖gradient (fun y : Point n => f (nu y) * zet ρ₀ ‖y‖) x‖ ^ 2 ≤
      L ^ 2 * f (nu x) ^ 2 + 4 / ρ₀ ^ 2 * ‖tangentGrad f (nu x)‖ ^ 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [gradient_Gf_zero f hρ, norm_zero]
    have h0 : (0 : ℝ) ≤ L ^ 2 * f (nu 0) ^ 2 + 4 / ρ₀ ^ 2 * ‖tangentGrad f (nu 0)‖ ^ 2 := by
      positivity
    simpa using h0
  · rw [norm_gradient_Gf_sq hf ρ₀ hx, mul_pow]
    have h1 : dzet ρ₀ ‖x‖ ^ 2 ≤ L ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hL ‖x‖) 2
      rwa [sq_abs] at h
    have h2 := zet_mul_inv_sq_le hρ (norm_pos_iff.mpr hx)
    exact add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _))
      (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

theorem energy_Gf_le (hn : 1 ≤ n) {f : Point n → ℝ} (hf : ContDiff ℝ 1 f) {ρ₀ L : ℝ}
    (hρ : 0 < ρ₀) (hL : ∀ r : ℝ, |dzet ρ₀ r| ≤ L) :
    energy (gamma0 n) (fun y : Point n => f (nu y) * zet ρ₀ ‖y‖) ≤
      L ^ 2 * ∫ θ : Sph n, f θ ^ 2 ∂(sphereUnif n) +
        4 / ρ₀ ^ 2 * ∫ θ : Sph n, ‖tangentGrad f θ‖ ^ 2 ∂(sphereUnif n) := by
  have := gamma0_isProbabilityMeasure n
  have hfc : Continuous f := hf.continuous
  have hk1 : BM (fun x : Point n => f (nu x) ^ 2) := BM_comp_nu (hfc.pow 2)
  have hk2 := BM_tangentGrad_nu hf
  have e1 : ∫ x, f (nu x) ^ 2 ∂(gamma0 n) = ∫ θ : Sph n, f θ ^ 2 ∂(sphereUnif n) :=
    integral_gamma0_comp_nu hn (k := fun y => f y ^ 2) hk1
  have e2 : ∫ x, ‖tangentGrad f (nu x)‖ ^ 2 ∂(gamma0 n) =
      ∫ θ : Sph n, ‖tangentGrad f θ‖ ^ 2 ∂(sphereUnif n) :=
    integral_gamma0_comp_nu hn (k := fun y => ‖tangentGrad f y‖ ^ 2) hk2
  have i1 : Integrable (fun x : Point n => L ^ 2 * f (nu x) ^ 2) (gamma0 n) :=
    (hk1.const_mul _).integrable _
  have i2 : Integrable (fun x : Point n => 4 / ρ₀ ^ 2 * ‖tangentGrad f (nu x)‖ ^ 2)
      (gamma0 n) := (hk2.const_mul _).integrable _
  have i12 : Integrable (fun x : Point n =>
      L ^ 2 * f (nu x) ^ 2 + 4 / ρ₀ ^ 2 * ‖tangentGrad f (nu x)‖ ^ 2) (gamma0 n) := i1.add i2
  unfold energy
  calc ∫ x, ‖gradient (fun y : Point n => f (nu y) * zet ρ₀ ‖y‖) x‖ ^ 2 ∂(gamma0 n)
      ≤ ∫ x, (L ^ 2 * f (nu x) ^ 2 + 4 / ρ₀ ^ 2 * ‖tangentGrad f (nu x)‖ ^ 2) ∂(gamma0 n) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) i12
          (Filter.Eventually.of_forall fun x =>
            norm_gradient_Gf_sq_le (hf.differentiable one_ne_zero) hρ hL x)
    _ = L ^ 2 * ∫ θ : Sph n, f θ ^ 2 ∂(sphereUnif n) +
        4 / ρ₀ ^ 2 * ∫ θ : Sph n, ‖tangentGrad f θ‖ ^ 2 ∂(sphereUnif n) := by
        rw [integral_add i1 i2, integral_const_mul, integral_const_mul, e1, e2]

theorem Gf_bounds {f : Point n → ℝ} (hf : ContDiff ℝ 1 f) {ρ₀ L : ℝ} (hρ : 0 < ρ₀)
    (hL : ∀ r : ℝ, |dzet ρ₀ r| ≤ L) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : Point n, |f (nu x) * zet ρ₀ ‖x‖| ≤ C) ∧
      ∃ G : ℝ, ∀ x : Point n, ‖gradient (fun y : Point n => f (nu y) * zet ρ₀ ‖y‖) x‖ ≤ G := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_unitBall hf.continuous
  obtain ⟨C', -, hC'⟩ := exists_gradient_bound hf
  refine ⟨⟨C, hC0, fun x => ?_⟩, Real.sqrt (L ^ 2 * C ^ 2 + 4 / ρ₀ ^ 2 * C' ^ 2), fun x => ?_⟩
  · rw [abs_mul, abs_of_nonneg (zet_nonneg _ _)]
    calc |f (nu x)| * zet ρ₀ ‖x‖ ≤ C * 1 :=
          mul_le_mul (hC _ (norm_nu_le x)) (zet_le_one _ _) (zet_nonneg _ _) hC0
      _ = C := mul_one C
  · have h1 := norm_gradient_Gf_sq_le (hf.differentiable one_ne_zero) hρ hL x
    have h2 : f (nu x) ^ 2 ≤ C ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hC _ (norm_nu_le x)) 2
      rwa [sq_abs] at h
    have h3 := hC' _ (norm_nu_le x)
    have h4 : ‖gradient (fun y : Point n => f (nu y) * zet ρ₀ ‖y‖) x‖ ^ 2 ≤
        L ^ 2 * C ^ 2 + 4 / ρ₀ ^ 2 * C' ^ 2 :=
      h1.trans (add_le_add (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
        (mul_le_mul_of_nonneg_left h3 (by positivity)))
    have h5 := Real.abs_le_sqrt h4
    rwa [abs_of_nonneg (norm_nonneg _)] at h5

/-- A defective log-Sobolev inequality on the sphere, from the Gaussian one. -/
theorem sphere_defective (hn : 1 ≤ n) {f : Point n → ℝ} (hf : ContDiff ℝ 1 f) {ρ₀ L : ℝ}
    (hρ : 0 < ρ₀) (hL : ∀ r : ℝ, |dzet ρ₀ r| ≤ L) :
    (∫ x, zet ρ₀ ‖x‖ ^ 2 ∂(gamma0 n)) * Ent (sphereUnif n) (fun θ : Sph n => f θ ^ 2) ≤
      4 / 3 * (L ^ 2 * ∫ θ : Sph n, f θ ^ 2 ∂(sphereUnif n) +
        4 / ρ₀ ^ 2 * ∫ θ : Sph n, ‖tangentGrad f θ‖ ^ 2 ∂(sphereUnif n)) := by
  have := gamma0_isProbabilityMeasure n
  obtain ⟨⟨C, -, hC⟩, G, hG⟩ := Gf_bounds hf hρ hL
  have h1 := gaussian_lsi (contDiff_Gf hf hρ) hC hG
  rw [ent_eq_Ent, Ent_Gf hn hf.continuous ρ₀] at h1
  have h2 := energy_Gf_le hn hf hρ hL
  have h3 : 0 ≤ Ent (gamma0 n) (fun x : Point n => zet ρ₀ ‖x‖ ^ 2) :=
    Ent_nonneg ((BM_zet_sq ρ₀).comp_measurable measurable_norm) fun x => sq_nonneg _
  have h4 : 0 ≤ ∫ θ : Sph n, f θ ^ 2 ∂(sphereUnif n) := integral_nonneg fun θ => sq_nonneg _
  nlinarith [mul_nonneg h4 h3]

theorem gradient_one_add_mul' {f : Point n → ℝ} (hf : Differentiable ℝ f) (ε : ℝ)
    (x : Point n) : gradient (fun y => 1 + ε * f y) x = ε • gradient f x := by
  have h1 := hasGradientAt_iff_hasFDerivAt.mp (hf x).hasGradientAt
  have h2 := (h1.const_mul ε).const_add 1
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (h2.congr_fderiv ?_))
  ext v
  simp

/-- The Poincaré inequality on the sphere in defective form, from the Gaussian one. -/
theorem sphere_poincare_aux (hn : 1 ≤ n) {g : Point n → ℝ} (hg : ContDiff ℝ 1 g) {ρ₀ L : ℝ}
    (hρ : 0 < ρ₀) (hL : ∀ r : ℝ, |dzet ρ₀ r| ≤ L)
    (hmean : ∫ θ : Sph n, g θ ∂(sphereUnif n) = 0) :
    2 * ((∫ θ : Sph n, g θ ^ 2 ∂(sphereUnif n)) * ∫ x, zet ρ₀ ‖x‖ ^ 2 ∂(gamma0 n)) ≤
      4 / 3 * (L ^ 2 * ∫ θ : Sph n, g θ ^ 2 ∂(sphereUnif n) +
        4 / ρ₀ ^ 2 * ∫ θ : Sph n, ‖tangentGrad g θ‖ ^ 2 ∂(sphereUnif n)) := by
  have := gamma0_isProbabilityMeasure n
  obtain ⟨⟨C, hC0, hC⟩, G, hG⟩ := Gf_bounds hg hρ hL
  have hGc : ContDiff ℝ 1 (fun y : Point n => g (nu y) * zet ρ₀ ‖y‖) := contDiff_Gf hg hρ
  have hGd : Differentiable ℝ (fun y : Point n => g (nu y) * zet ρ₀ ‖y‖) :=
    hGc.differentiable one_ne_zero
  have hBM : BM (fun x : Point n => g (nu x) * zet ρ₀ ‖x‖) :=
    (BM_comp_nu hg.continuous).mul ((BM_zet ρ₀).comp_measurable measurable_norm)
  have hm0 : ∫ x, g (nu x) * zet ρ₀ ‖x‖ ∂(gamma0 n) = 0 := by
    rw [integral_gamma0_prod hn (k := g) (ξ := zet ρ₀) (BM_comp_nu hg.continuous) (BM_zet ρ₀),
      hmean, zero_mul]
  have hA : ∀ ε : ℝ, 0 < ε → ε * C ≤ 1 / 2 →
      Ent (gamma0 n) (fun x : Point n => (1 + ε * (g (nu x) * zet ρ₀ ‖x‖)) ^ 2) ≤
        ε ^ 2 * (4 / 3 * energy (gamma0 n) (fun y : Point n => g (nu y) * zet ρ₀ ‖y‖)) := by
    intro ε hε _
    have hc1 : ContDiff ℝ 1 (fun x : Point n => 1 + ε * (g (nu x) * zet ρ₀ ‖x‖)) :=
      contDiff_const.add (contDiff_const.mul hGc)
    have hb1 : ∀ x : Point n, |1 + ε * (g (nu x) * zet ρ₀ ‖x‖)| ≤ 1 + ε * C := by
      intro x
      calc |1 + ε * (g (nu x) * zet ρ₀ ‖x‖)| ≤ |(1 : ℝ)| + |ε * (g (nu x) * zet ρ₀ ‖x‖)| :=
            abs_add_le _ _
        _ = 1 + ε * |g (nu x) * zet ρ₀ ‖x‖| := by rw [abs_one, abs_mul, abs_of_pos hε]
        _ ≤ 1 + ε * C := by
            have := mul_le_mul_of_nonneg_left (hC x) hε.le
            linarith
    have hb2 : ∀ x : Point n,
        ‖gradient (fun x : Point n => 1 + ε * (g (nu x) * zet ρ₀ ‖x‖)) x‖ ≤ ε * G := by
      intro x
      rw [gradient_one_add_mul' hGd, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      exact mul_le_mul_of_nonneg_left (hG x) hε.le
    have h1 := gaussian_lsi hc1 hb1 hb2
    rw [ent_eq_Ent] at h1
    have h2 : energy (gamma0 n) (fun x : Point n => 1 + ε * (g (nu x) * zet ρ₀ ‖x‖)) =
        ε ^ 2 * energy (gamma0 n) (fun y : Point n => g (nu y) * zet ρ₀ ‖y‖) := by
      unfold energy
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      show ‖gradient (fun x : Point n => 1 + ε * (g (nu x) * zet ρ₀ ‖x‖)) x‖ ^ 2 =
        ε ^ 2 * ‖gradient (fun y : Point n => g (nu y) * zet ρ₀ ‖y‖) x‖ ^ 2
      rw [gradient_one_add_mul' hGd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h2] at h1
    linarith
  have h5 := two_mul_integral_sq_le hBM hC0 hC hm0 hA
  rw [integral_Gf_sq hn hg.continuous ρ₀] at h5
  have h6 := energy_Gf_le hn hg hρ hL
  linarith

theorem tangentGrad_sub_const (f : Point n → ℝ) (a : ℝ) (y : Point n) :
    tangentGrad (fun z => f z - a) y = tangentGrad f y := by
  have h : gradient (fun z => f z - a) y = gradient f y := by
    unfold gradient
    rw [fderiv_sub_const]
  unfold tangentGrad
  rw [h]

/-- **Log-Sobolev inequality for the uniform measure on the unit sphere** of `ℝⁿ`, with
constant of order `1/n`. -/
theorem sphere_lsi : ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ f : Point n → ℝ, ContDiff ℝ 1 f →
    Ent (sphereUnif n) (fun θ : Sph n => f θ ^ 2) ≤
      300 / n * ∫ θ : Sph n, ‖tangentGrad f θ‖ ^ 2 ∂(sphereUnif n) := by
  obtain ⟨K, hK0, hK⟩ := exists_deriv_smoothTransition_bound
  refine ⟨max 16 ⌈43 * K ^ 2⌉₊, fun n hn f hf => ?_⟩
  have hn16 : 16 ≤ n := (le_max_left _ _).trans hn
  have hn1 : 1 ≤ n := by omega
  have hnK : 43 * K ^ 2 ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  have hn' : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < n := by linarith
  have := sphereUnif_isProbabilityMeasure hn1
  have hρ : 0 < Real.sqrt n / 2 := by positivity
  have hρ2 : (Real.sqrt n / 2) ^ 2 = (n : ℝ) / 4 := by
    rw [div_pow, Real.sq_sqrt hn0.le]
    norm_num
  have hL := abs_dzet_le hK hρ
  have hL2 : (2 * K / (Real.sqrt n / 2)) ^ 2 ≤ 3 / 8 := by
    rw [div_pow, hρ2, div_le_iff₀ (by positivity)]
    nlinarith
  have e4 : 4 / (Real.sqrt n / 2) ^ 2 = 16 / (n : ℝ) := by
    rw [hρ2]
    field_simp
    norm_num
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∫ θ : Sph n, f θ ∂(sphereUnif n) := ⟨_, rfl⟩
  have hg : ContDiff ℝ 1 (fun y : Point n => f y - a) := hf.sub contDiff_const
  have hBf : BM (fun θ : Sph n => f θ) := BM_sphere hf.continuous
  have hBg : BM (fun θ : Sph n => f θ - a) := BM_sphere hg.continuous
  have hmean : ∫ θ : Sph n, (f θ - a) ∂(sphereUnif n) = 0 := by
    rw [integral_sub (hBf.integrable _) (integrable_const a), integral_const, probReal_univ,
      one_smul, ← ha, sub_self]
  have S1 := sphere_defective hn1 hg hρ hL
  have S2 := sphere_poincare_aux hn1 hg hρ hL hmean
  have hA := A2_ge hn16
  have hsh := Ent_shift_le (μ := sphereUnif n) hBg a
  have e1 : (fun θ : Sph n => (f θ - a + a) ^ 2) = fun θ : Sph n => f θ ^ 2 := by
    funext θ
    rw [sub_add_cancel]
  rw [e1] at hsh
  have e2 : (fun θ : Sph n => ‖tangentGrad (fun y : Point n => f y - a) θ‖ ^ 2) =
      fun θ : Sph n => ‖tangentGrad f θ‖ ^ 2 := by
    funext θ
    rw [tangentGrad_sub_const]
  rw [e2, e4] at S1 S2
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ∫ θ : Sph n, (f θ - a) ^ 2 ∂(sphereUnif n) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∫ θ : Sph n, ‖tangentGrad f θ‖ ^ 2 ∂(sphereUnif n) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Ent (sphereUnif n) (fun θ : Sph n => (f θ - a) ^ 2) := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ∫ x, zet (Real.sqrt n / 2) ‖x‖ ^ 2 ∂(gamma0 n) := ⟨_, rfl⟩
  rw [← hm, ← hD, ← hE, ← hAdef] at S1
  rw [← hm, ← hD, ← hAdef] at S2
  rw [← hm, ← hE] at hsh
  rw [← hAdef] at hA
  rw [← hD]
  have hm0 : 0 ≤ m := by
    rw [hm]
    exact integral_nonneg fun θ => sq_nonneg _
  have hD0 : 0 ≤ D := by
    rw [hD]
    exact integral_nonneg fun θ => sq_nonneg _
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact Ent_nonneg hBg.sq fun θ => sq_nonneg _
  have hDn : 0 ≤ D / n := div_nonneg hD0 hn0.le
  have e5 : 16 / (n : ℝ) * D = 16 * (D / n) := by ring
  have e6 : 300 / (n : ℝ) * D = 300 * (D / n) := by ring
  rw [e5] at S1 S2
  rw [e6]
  have hLm : (2 * K / (Real.sqrt n / 2)) ^ 2 * m ≤ 3 / 8 * m :=
    mul_le_mul_of_nonneg_right hL2 hm0
  have h2 : m ≤ 2 * (m * A) := by nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hA)]
  have h3 : E ≤ 2 * (A * E) := by nlinarith [mul_nonneg hE0 (sub_nonneg.mpr hA)]
  have hm' : m ≤ 128 / 3 * (D / n) := by linarith
  linarith

end SphereLSI

/-! ### Elementary tools for the Hardy quantities -/

section HardyTools

/-- `v ↦ v log(e⁹ / v)`. -/
noncomputable def Lg (v : ℝ) : ℝ := v * (9 - Real.log v)

theorem Lg_mono {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ Real.exp 8) : Lg u ≤ Lg v := by
  unfold Lg
  have hv0 : 0 < v := lt_of_lt_of_le hu huv
  have h1 : Real.log v ≤ 8 := by
    have h := Real.log_le_log hv0 hv
    rwa [Real.log_exp] at h
  have h2 : Real.log v - Real.log u ≤ v / u - 1 := by
    rw [← Real.log_div hv0.ne' hu.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hv0 hu)
  have h3 : u * (Real.log v - Real.log u) ≤ v - u := by
    have h := mul_le_mul_of_nonneg_left h2 hu.le
    have e : u * (v / u - 1) = v - u := by field_simp
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr h1)]

theorem Lg_nonneg {v : ℝ} (hv : 0 < v) (hv9 : v ≤ Real.exp 9) : 0 ≤ Lg v := by
  unfold Lg
  have h := Real.log_le_log hv hv9
  rw [Real.log_exp] at h
  exact mul_nonneg hv.le (by linarith)

theorem Lg_exp_mul {A v : ℝ} (hA : 0 ≤ A) (hv : 0 < v) :
    Lg (Real.exp A * v) ≤ Real.exp A * Lg v := by
  unfold Lg
  rw [Real.log_mul (Real.exp_pos A).ne' hv.ne', Real.log_exp, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos A).le
  nlinarith [mul_nonneg hv.le hA]

theorem phi_pos (s : ℝ) : 0 < phi s := by
  unfold phi
  positivity

theorem continuous_phi : Continuous phi := by
  unfold phi
  fun_prop

theorem phi_eq : phi = fun s : ℝ => Real.exp (-(1 / 2) * s ^ 2) / Real.sqrt (2 * Real.pi) := by
  funext s
  unfold phi
  congr 2
  ring

theorem integrable_phi : Integrable phi := by
  rw [phi_eq]
  exact (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).div_const _

theorem integral_phi : ∫ s, phi s = 1 := by
  have h2 : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [phi_eq, integral_div, integral_gaussian, show Real.pi / (1 / 2) = 2 * Real.pi by ring]
  exact div_self h2.ne'

/-- Completing the square for a tilted Gaussian density. -/
theorem exp_mul_phi (β t s : ℝ) :
    Real.exp (2 * β * t * (s - t)) * phi s =
      Real.exp (-(2 * β * (1 - β) * t ^ 2)) * phi (s - 2 * β * t) := by
  unfold phi
  rw [← mul_div_assoc, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

theorem integral_Ioi_phi_sub (x c : ℝ) :
    ∫ s in Set.Ioi x, phi (s - c) = ∫ s in Set.Ioi (x - c), phi s := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_sub_right_eq_self (fun s => (Set.Ioi (x - c)).indicator phi s) c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  by_cases hs : x < s
  · have h1 : s ∈ Set.Ioi x := hs
    have h2 : s - c ∈ Set.Ioi (x - c) := by
      show x - c < s - c
      linarith
    simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  · have h1 : s ∉ Set.Ioi x := hs
    have h2 : s - c ∉ Set.Ioi (x - c) := by
      show ¬ (x - c < s - c)
      intro h
      exact hs (by linarith)
    simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

theorem intervalIntegral_le_Ioi {F G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : IntervalIntegrable F volume a b) (hG : Integrable G) (hG0 : ∀ s, 0 ≤ G s)
    (h : ∀ s ∈ Set.Icc a b, F s ≤ G s) :
    ∫ s in a..b, F s ≤ ∫ s in Set.Ioi a, G s := by
  have h1 : ∫ s in a..b, F s ≤ ∫ s in a..b, G s :=
    intervalIntegral.integral_mono_on hab hF hG.intervalIntegrable h
  have e := intervalIntegral.integral_of_le (f := G) (μ := volume) hab
  rw [e] at h1
  exact h1.trans (setIntegral_mono_set hG.integrableOn (Filter.Eventually.of_forall hG0)
    (Filter.Eventually.of_forall fun s hs => Set.Ioc_subset_Ioi_self hs))

theorem integral_inv_sq_le {b x₀ x : ℝ} (hb : 0 < b) (hx : x₀ ≤ x) :
    ∫ s in x₀..x, 1 / (1 + b * (x - s)) ^ 2 ≤ 1 / b := by
  have hpos : ∀ s ∈ Set.uIcc x₀ x, 0 < 1 + b * (x - s) := by
    intro s hs
    rw [Set.uIcc_of_le hx] at hs
    have := mul_nonneg hb.le (sub_nonneg.mpr hs.2)
    linarith
  have hderiv : ∀ s ∈ Set.uIcc x₀ x,
      HasDerivAt (fun s : ℝ => (b * (1 + b * (x - s)))⁻¹) (1 / (1 + b * (x - s)) ^ 2) s := by
    intro s hs
    have hp := hpos s hs
    have h1 : HasDerivAt (fun s : ℝ => b * (1 + b * (x - s))) (b * (b * (0 - 1))) s :=
      ((((hasDerivAt_const s x).sub (hasDerivAt_id' s)).const_mul b).const_add 1).const_mul b
    have h2 := h1.inv (mul_pos hb hp).ne'
    refine h2.congr_deriv ?_
    rw [div_eq_div_iff (pow_ne_zero 2 (mul_pos hb hp).ne') (pow_ne_zero 2 hp.ne')]
    ring
  have hcont : ContinuousOn (fun s : ℝ => 1 / (1 + b * (x - s)) ^ 2) (Set.uIcc x₀ x) := by
    refine continuousOn_const.div (by fun_prop) fun s hs => ?_
    exact pow_ne_zero 2 (hpos s hs).ne'
  have hftc : ∫ s in x₀..x, 1 / (1 + b * (x - s)) ^ 2 =
      (b * (1 + b * (x - x)))⁻¹ - (b * (1 + b * (x - x₀)))⁻¹ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hftc]
  have h0 : 0 < 1 + b * (x - x₀) := hpos x₀ Set.left_mem_uIcc
  have e : (b * (1 + b * (x - x)))⁻¹ = 1 / b := by
    rw [sub_self, mul_zero, add_zero, mul_one, one_div]
  rw [e]
  have : 0 ≤ (b * (1 + b * (x - x₀)))⁻¹ := (inv_pos.mpr (mul_pos hb h0)).le
  linarith

theorem sq_lt_of_abs_lt_sqrt {s D : ℝ} (hD : 0 ≤ D) (hs : |s| < Real.sqrt D) : s ^ 2 < D := by
  calc s ^ 2 = |s| ^ 2 := (sq_abs s).symm
    _ < Real.sqrt D ^ 2 := pow_lt_pow_left₀ hs (abs_nonneg s) two_ne_zero
    _ = D := Real.sq_sqrt hD

theorem latDensity_eq_mul {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs : |s| < Real.sqrt d) :
    latDensity d s = latDensity d 0 * (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 3) / 2) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h0 : |(0 : ℝ)| < Real.sqrt d := by
    rw [abs_zero]
    exact Real.sqrt_pos.mpr hd0
  unfold latDensity
  rw [if_pos hs, if_pos h0]
  simp

theorem latDensity_eq_zero {d : ℕ} {s : ℝ} (hs : Real.sqrt d ≤ |s|) : latDensity d s = 0 := by
  unfold latDensity
  rw [if_neg (not_lt.mpr hs)]

/-- With `v(s) = (1 - s²/d)^{(d-3)/2}` and `I(a) = ∫_a^{√d} v`:
`((d-1)/d) I(a) ≤ (1 - a²/d)^{(d-1)/2} / a ≤ ((d-1)/d + 1/a²) I(a)`. -/
theorem mills {D a : ℝ} (hD : 4 ≤ D) (ha : 0 < a) (haD : a ≤ Real.sqrt D) :
    (D - 1) / D * (∫ s in a..Real.sqrt D, (1 - s ^ 2 / D) ^ ((D - 3) / 2)) ≤
        (1 - a ^ 2 / D) ^ ((D - 1) / 2) / a ∧
      (1 - a ^ 2 / D) ^ ((D - 1) / 2) / a ≤
        ((D - 1) / D + 1 / a ^ 2) * ∫ s in a..Real.sqrt D, (1 - s ^ 2 / D) ^ ((D - 3) / 2) := by
  have hD0 : 0 < D := by linarith
  have hp3 : 0 ≤ (D - 3) / 2 := by linarith
  have hp1 : 1 ≤ (D - 1) / 2 := by linarith
  have hcv : Continuous fun s : ℝ => (1 - s ^ 2 / D) ^ ((D - 3) / 2) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inr hp3
  have hcb : Continuous fun s : ℝ => (1 - s ^ 2 / D) ^ ((D - 1) / 2) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by linarith)
  have hderiv : ∀ s ∈ Set.uIcc a (Real.sqrt D),
      HasDerivAt (fun s : ℝ => (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s)
        (-((D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
          (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2)) s := by
    intro s hs
    rw [Set.uIcc_of_le haD] at hs
    have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
    have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / D) (-(2 * s / D)) s := by
      have := (((hasDerivAt_id' s).pow 2).div_const D).const_sub 1
      simpa using this
    have h2 := h1.rpow_const (p := (D - 1) / 2) (Or.inr hp1)
    have h3 := h2.div (hasDerivAt_id' s) hs0.ne'
    have e : (D - 1) / 2 - 1 = (D - 3) / 2 := by ring
    rw [e] at h3
    refine h3.congr_deriv ?_
    field_simp
    ring
  have hcψ : ContinuousOn (fun s : ℝ => (D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
      (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2) (Set.uIcc a (Real.sqrt D)) := by
    rw [Set.uIcc_of_le haD]
    refine (continuous_const.mul hcv).continuousOn.add
      (hcb.continuousOn.div (continuous_pow 2).continuousOn fun s hs => ?_)
    exact pow_ne_zero 2 (lt_of_lt_of_le ha hs.1).ne'
  have hψi : IntervalIntegrable (fun s : ℝ => (D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
      (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2) volume a (Real.sqrt D) :=
    hcψ.intervalIntegrable
  have hvi : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2 / D) ^ ((D - 3) / 2)) volume a
      (Real.sqrt D) := hcv.intervalIntegrable _ _
  have hftc : ∫ s in a..Real.sqrt D, -((D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
        (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2) =
      (1 - Real.sqrt D ^ 2 / D) ^ ((D - 1) / 2) / Real.sqrt D -
        (1 - a ^ 2 / D) ^ ((D - 1) / 2) / a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hψi.neg
  have hend : (1 - Real.sqrt D ^ 2 / D) ^ ((D - 1) / 2) / Real.sqrt D = 0 := by
    rw [Real.sq_sqrt hD0.le, div_self hD0.ne', sub_self,
      Real.zero_rpow (by linarith : (D - 1) / 2 ≠ 0), zero_div]
  rw [hend, zero_sub, intervalIntegral.integral_neg, neg_inj] at hftc
  have hpt : ∀ s ∈ Set.Icc a (Real.sqrt D),
      (D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) ≤
          (D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
            (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2 ∧
        (D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
            (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2 ≤
          ((D - 1) / D + 1 / a ^ 2) * (1 - s ^ 2 / D) ^ ((D - 3) / 2) := by
    intro s hs
    have hs0 : 0 < s := lt_of_lt_of_le ha hs.1
    have hsD : s ^ 2 ≤ D := by
      calc s ^ 2 ≤ Real.sqrt D ^ 2 := pow_le_pow_left₀ hs0.le hs.2 2
        _ = D := Real.sq_sqrt hD0.le
    have hx0 : 0 ≤ 1 - s ^ 2 / D := by
      rw [sub_nonneg, div_le_one hD0]
      exact hsD
    have hx1 : 1 - s ^ 2 / D ≤ 1 := by
      have : 0 ≤ s ^ 2 / D := by positivity
      linarith
    have hv0 : 0 ≤ (1 - s ^ 2 / D) ^ ((D - 3) / 2) := Real.rpow_nonneg hx0 _
    have hb0 : 0 ≤ (1 - s ^ 2 / D) ^ ((D - 1) / 2) := Real.rpow_nonneg hx0 _
    have hbv : (1 - s ^ 2 / D) ^ ((D - 1) / 2) ≤ (1 - s ^ 2 / D) ^ ((D - 3) / 2) :=
      Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 hp3 (by linarith)
    constructor
    · have : 0 ≤ (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2 := by positivity
      linarith
    · have h2 : (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2 ≤
          (1 - s ^ 2 / D) ^ ((D - 3) / 2) / a ^ 2 :=
        div_le_div₀ hv0 hbv (by positivity) (pow_le_pow_left₀ ha.le hs.1 2)
      calc (D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
            (1 - s ^ 2 / D) ^ ((D - 1) / 2) / s ^ 2
          ≤ (D - 1) / D * (1 - s ^ 2 / D) ^ ((D - 3) / 2) +
            (1 - s ^ 2 / D) ^ ((D - 3) / 2) / a ^ 2 := by linarith
        _ = _ := by ring
  have hlow := intervalIntegral.integral_mono_on haD (hvi.const_mul ((D - 1) / D)) hψi
    (fun s hs => (hpt s hs).1)
  have hup := intervalIntegral.integral_mono_on haD hψi
    (hvi.const_mul ((D - 1) / D + 1 / a ^ 2)) (fun s hs => (hpt s hs).2)
  rw [intervalIntegral.integral_const_mul] at hlow hup
  rw [hftc] at hlow hup
  exact ⟨hlow, hup⟩
theorem latDensity_of_nonneg_lt {d : ℕ} (hd : 1 ≤ d) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < Real.sqrt d) :
    latDensity d s = latDensity d 0 * (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 3) / 2) :=
  latDensity_eq_mul hd (by rwa [abs_of_nonneg hs0])

theorem sq_lt_of_lt_sqrt {s D : ℝ} (hD : 0 ≤ D) (hs0 : 0 ≤ s) (hs : s < Real.sqrt D) :
    s ^ 2 < D := sq_lt_of_abs_lt_sqrt hD (by rwa [abs_of_nonneg hs0])

theorem one_sub_pos_of_lt_sqrt {s D : ℝ} (hD : 0 < D) (hs0 : 0 ≤ s) (hs : s < Real.sqrt D) :
    0 < 1 - s ^ 2 / D := by
  rw [sub_pos, div_lt_one hD]
  exact sq_lt_of_lt_sqrt hD.le hs0 hs

/-- The tail of the latitude density. -/
theorem baseline_tail {d : ℕ} (hd : 5 ≤ d) (hc0 : 0 < latDensity d 0)
    (hqi : Integrable (latDensity d)) {x : ℝ} (hx0 : 0 < x) (hxd : x < Real.sqrt d) :
    0 < ∫ s in x..Real.sqrt d, latDensity d s ∧
      ∫ s in x..Real.sqrt d, latDensity d s ≤
        latDensity d 0 * ((d : ℝ) / ((d : ℝ) - 1)) *
          (1 - x ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2) / x := by
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd1' : (d : ℝ) - 1 ≠ 0 := hd1.ne'
  have hp0 : 0 ≤ ((d : ℝ) - 3) / 2 := by linarith
  have hcv : Continuous fun s : ℝ => (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 3) / 2) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inr hp0
  constructor
  · refine intervalIntegral.intervalIntegral_pos_of_pos_on hqi.intervalIntegrable
      (fun s hs => ?_) hxd
    have hs0 : 0 ≤ s := by linarith [hs.1]
    rw [latDensity_of_nonneg_lt (by omega) hs0 hs.2]
    exact mul_pos hc0 (Real.rpow_pos_of_pos (one_sub_pos_of_lt_sqrt hd0 hs0 hs.2) _)
  · have hm := (mills (D := (d : ℝ)) (by linarith) hx0 hxd.le).1
    have h1 : ∫ s in x..Real.sqrt d, latDensity d s ≤
        ∫ s in x..Real.sqrt d,
          latDensity d 0 * (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 3) / 2) := by
      refine intervalIntegral.integral_mono_on hxd.le hqi.intervalIntegrable
        ((hcv.const_mul _).intervalIntegrable _ _) fun s hs => ?_
      rcases hs.2.lt_or_eq with h | h
      · rw [latDensity_of_nonneg_lt (by omega) (by linarith [hs.1]) h]
      · rw [latDensity_eq_zero (by rw [h, abs_of_nonneg (Real.sqrt_nonneg _)])]
        refine mul_nonneg hc0.le (Real.rpow_nonneg ?_ _)
        rw [h, Real.sq_sqrt hd0.le, div_self hd0.ne', sub_self]
    rw [intervalIntegral.integral_const_mul] at h1
    have hI : ∫ s in x..Real.sqrt d, (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 3) / 2) ≤
        (d : ℝ) / ((d : ℝ) - 1) * ((1 - x ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2) / x) := by
      have h2 := mul_le_mul_of_nonneg_left hm (div_pos hd0 hd1).le
      have e2 : (d : ℝ) / ((d : ℝ) - 1) * (((d : ℝ) - 1) / d *
          ∫ s in x..Real.sqrt d, (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 3) / 2)) =
          ∫ s in x..Real.sqrt d, (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 3) / 2) := by
        field_simp
      linarith
    calc ∫ s in x..Real.sqrt d, latDensity d s
        ≤ latDensity d 0 *
          ∫ s in x..Real.sqrt d, (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 3) / 2) := h1
      _ ≤ latDensity d 0 * ((d : ℝ) / ((d : ℝ) - 1) *
          ((1 - x ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2) / x)) :=
          mul_le_mul_of_nonneg_left hI hc0.le
      _ = latDensity d 0 * ((d : ℝ) / ((d : ℝ) - 1)) *
          (1 - x ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2) / x := by ring

/-- Bernoulli's inequality for the profile `(1 - s²/D)^κ`. -/
theorem baseline_pointwise {D x s κ : ℝ} (hκ : 2 ≤ κ) (hx0 : 0 < x) (hxD : x ^ 2 < D)
    (hs0 : 0 ≤ s) (hsx : s ≤ x) :
    (1 - x ^ 2 / D) ^ κ * (1 + κ * x / (2 * (D - x ^ 2)) * (x - s)) ^ 2 ≤
      (1 - s ^ 2 / D) ^ κ := by
  have hD0 : 0 < D := lt_of_le_of_lt (sq_nonneg x) hxD
  have hdx : 0 < D - x ^ 2 := by linarith
  have hdx' : D - x ^ 2 ≠ 0 := hdx.ne'
  have hw0 : 0 < 1 - x ^ 2 / D := by
    rw [sub_pos, div_lt_one hD0]
    exact hxD
  have hsD : s ^ 2 < D := lt_of_le_of_lt (pow_le_pow_left₀ hs0 hsx 2) hxD
  have hv0 : 0 < 1 - s ^ 2 / D := by
    rw [sub_pos, div_lt_one hD0]
    exact hsD
  have hz : 0 ≤ x * (x - s) / (D - x ^ 2) :=
    div_nonneg (mul_nonneg hx0.le (sub_nonneg.mpr hsx)) hdx.le
  have hratio : 1 + x * (x - s) / (D - x ^ 2) ≤ (1 - s ^ 2 / D) / (1 - x ^ 2 / D) := by
    have e2 : (1 + x * (x - s) / (D - x ^ 2)) * (1 - x ^ 2 / D) = 1 - x * s / D := by
      field_simp
      ring
    rw [le_div_iff₀ hw0, e2]
    have h3 : s ^ 2 / D ≤ x * s / D := by
      refine div_le_div_of_nonneg_right ?_ hD0.le
      rw [sq]
      exact mul_le_mul_of_nonneg_right hsx hs0
    linarith
  have h1 := one_add_mul_self_le_rpow_one_add
    (s := x * (x - s) / (D - x ^ 2)) (by linarith) (p := κ / 2) (by linarith)
  have e3 : 1 + κ / 2 * (x * (x - s) / (D - x ^ 2)) = 1 + κ * x / (2 * (D - x ^ 2)) * (x - s) := by
    field_simp
  rw [e3] at h1
  have hb0 : 0 ≤ 1 + κ * x / (2 * (D - x ^ 2)) * (x - s) := by
    rw [← e3]
    have : 0 ≤ κ / 2 * (x * (x - s) / (D - x ^ 2)) := mul_nonneg (by linarith) hz
    linarith
  have h2 := pow_le_pow_left₀ hb0 h1 2
  have e4 : ((1 + x * (x - s) / (D - x ^ 2)) ^ (κ / 2)) ^ 2 =
      (1 + x * (x - s) / (D - x ^ 2)) ^ κ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  rw [e4] at h2
  have h3 : (1 + x * (x - s) / (D - x ^ 2)) ^ κ ≤ ((1 - s ^ 2 / D) / (1 - x ^ 2 / D)) ^ κ :=
    Real.rpow_le_rpow (by linarith) hratio (by linarith)
  rw [Real.div_rpow hv0.le hw0.le] at h3
  have hΘ0 : 0 < (1 - x ^ 2 / D) ^ κ := Real.rpow_pos_of_pos hw0 _
  have h4 := (le_div_iff₀ hΘ0).mp (h2.trans h3)
  linarith [mul_comm ((1 - x ^ 2 / D) ^ κ) ((1 + κ * x / (2 * (D - x ^ 2)) * (x - s)) ^ 2)]

/-- The integral of the reciprocal of `(d - s²) q_d`. -/
theorem baseline_recip {d : ℕ} (hd : 5 ≤ d) (hc0 : 0 < latDensity d 0) {x₀ x : ℝ}
    (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hxd : x < Real.sqrt d) :
    0 ≤ ∫ s in x₀..x, 1 / (((d : ℝ) - s ^ 2) * latDensity d s) ∧
      ∫ s in x₀..x, 1 / (((d : ℝ) - s ^ 2) * latDensity d s) ≤
        4 * (1 - x ^ 2 / (d : ℝ)) / (latDensity d 0 * ((d : ℝ) - 1) * x *
          (1 - x ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2)) := by
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd1' : (d : ℝ) - 1 ≠ 0 := hd1.ne'
  have hx0 : 0 < x := lt_of_lt_of_le hx₀ hx
  have hxD : x ^ 2 < d := sq_lt_of_lt_sqrt hd0.le hx0.le hxd
  have hdx : 0 < (d : ℝ) - x ^ 2 := by linarith
  have hdx' : (d : ℝ) - x ^ 2 ≠ 0 := hdx.ne'
  have hp : ((d : ℝ) - 3) / 2 + 1 = ((d : ℝ) - 1) / 2 := by ring
  have hp0 : 0 ≤ ((d : ℝ) - 3) / 2 := by linarith
  have hκ2 : (2 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by linarith
  have hw0 : 0 < 1 - x ^ 2 / (d : ℝ) := one_sub_pos_of_lt_sqrt hd0 hx0.le hxd
  have hΘ0 : 0 < (1 - x ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hw0 _
  have hcv : Continuous fun s : ℝ => (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 3) / 2) :=
    Continuous.rpow_const (by fun_prop) fun _ => Or.inr hp0
  have hin : ∀ s ∈ Set.Icc x₀ x, 0 ≤ s ∧ s < Real.sqrt d := fun s hs =>
    ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hxd⟩
  have hprod : ∀ s ∈ Set.Icc x₀ x, ((d : ℝ) - s ^ 2) * latDensity d s =
      (d : ℝ) * latDensity d 0 * (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2) := by
    intro s hs
    obtain ⟨hs0, hsd⟩ := hin s hs
    rw [latDensity_of_nonneg_lt (by omega) hs0 hsd, ← hp,
      Real.rpow_add_one (one_sub_pos_of_lt_sqrt hd0 hs0 hsd).ne']
    field_simp
  have hprodpos : ∀ s ∈ Set.Icc x₀ x,
      0 < (d : ℝ) * latDensity d 0 * (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2) := by
    intro s hs
    obtain ⟨hs0, hsd⟩ := hin s hs
    exact mul_pos (mul_pos hd0 hc0)
      (Real.rpow_pos_of_pos (one_sub_pos_of_lt_sqrt hd0 hs0 hsd) _)
  constructor
  · refine intervalIntegral.integral_nonneg hx fun s hs => ?_
    rw [hprod s hs]
    exact one_div_nonneg.mpr (hprodpos s hs).le
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = ((d : ℝ) - 1) / 2 * x / (2 * ((d : ℝ) - x ^ 2)) := ⟨_, rfl⟩
  have hb : 0 < b := by
    rw [hbdef]
    exact div_pos (mul_pos (by linarith) hx0) (by linarith)
  have hbs : ∀ s : ℝ, s ≤ x → 0 < 1 + b * (x - s) := by
    intro s hs
    have := mul_nonneg hb.le (sub_nonneg.mpr hs)
    linarith
  have hpt : ∀ s ∈ Set.Icc x₀ x, 1 / (((d : ℝ) - s ^ 2) * latDensity d s) ≤
      1 / ((d : ℝ) * latDensity d 0 * (1 - x ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2)) *
        (1 / (1 + b * (x - s)) ^ 2) := by
    intro s hs
    obtain ⟨hs0, hsd⟩ := hin s hs
    have hB := baseline_pointwise (D := (d : ℝ)) hκ2 hx0 hxD hs0 hs.2
    rw [← hbdef] at hB
    rw [hprod s hs, one_div_mul_one_div]
    refine one_div_le_one_div_of_le
      (mul_pos (mul_pos (mul_pos hd0 hc0) hΘ0) (pow_pos (hbs s hs.2) 2)) ?_
    have h5 := mul_le_mul_of_nonneg_left hB (mul_pos hd0 hc0).le
    linarith [mul_assoc ((d : ℝ) * latDensity d 0)
      ((1 - x ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2)) ((1 + b * (x - s)) ^ 2)]
  have hJint : IntervalIntegrable
      (fun s : ℝ => 1 / (((d : ℝ) - s ^ 2) * latDensity d s)) volume x₀ x := by
    refine ContinuousOn.intervalIntegrable_of_Icc hx (ContinuousOn.congr
      (f := fun s : ℝ => 1 / ((d : ℝ) * latDensity d 0 *
        (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2))) ?_ ?_)
    · refine continuousOn_const.div (continuousOn_const.mul
        (Continuous.rpow_const (by fun_prop) fun _ => Or.inr (by linarith)).continuousOn)
        fun s hs => (hprodpos s hs).ne'
    · intro s hs
      show 1 / (((d : ℝ) - s ^ 2) * latDensity d s) = _
      rw [hprod s hs]
  have hG : IntervalIntegrable (fun s : ℝ =>
      1 / ((d : ℝ) * latDensity d 0 * (1 - x ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2)) *
        (1 / (1 + b * (x - s)) ^ 2)) volume x₀ x := by
    refine ContinuousOn.intervalIntegrable_of_Icc hx
      (continuousOn_const.mul (continuousOn_const.div (by fun_prop) fun s hs => ?_))
    exact pow_ne_zero 2 (hbs s hs.2).ne'
  have h1 := intervalIntegral.integral_mono_on hx hJint hG hpt
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 := integral_inv_sq_le hb hx
  have h3 : 1 / ((d : ℝ) * latDensity d 0 * (1 - x ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2)) *
      ∫ s in x₀..x, 1 / (1 + b * (x - s)) ^ 2 ≤
      1 / ((d : ℝ) * latDensity d 0 * (1 - x ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2)) * (1 / b) :=
    mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr (mul_pos (mul_pos hd0 hc0) hΘ0).le)
  have e : 1 / ((d : ℝ) * latDensity d 0 * (1 - x ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2)) *
      (1 / b) = 4 * (1 - x ^ 2 / (d : ℝ)) / (latDensity d 0 * ((d : ℝ) - 1) * x *
        (1 - x ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2)) := by
    rw [hbdef]
    have hc' : latDensity d 0 ≠ 0 := hc0.ne'
    have hΘ' : (1 - x ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 1) / 2) ≠ 0 := hΘ0.ne'
    field_simp
    ring
  linarith

/-- The arithmetic at the end of the far-region estimate. -/
theorem baseline_arith {D x w κ : ℝ} (hD : 5 ≤ D) (hx1 : 1 ≤ x) (hw0 : 0 < w) (hw1 : w ≤ 1)
    (hw : 1 - w = x ^ 2 / D) (hκ : κ = (D - 1) / 2) :
    (10 + x + κ * (-Real.log w)) * (4 * D * w / ((D - 1) ^ 2 * x ^ 2)) ≤ 100 / D := by
  have hD0 : 0 < D := by linarith
  have hD1 : 0 < D - 1 := by linarith
  have hx0 : 0 < x := by linarith
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    linarith
  have hx2 : x ≤ x ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left hx0.le hx1
  have ha : w * (10 + x) ≤ 11 * x ^ 2 := by
    have h1 : w * (10 + x) ≤ 1 * (10 + x) := mul_le_mul_of_nonneg_right hw1 (by linarith)
    linarith
  have hb' : w * (-Real.log w) ≤ x ^ 2 / D := by
    have h := Real.one_sub_inv_le_log_of_pos hw0
    have h2 : w * (-Real.log w) ≤ w * (w⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hw0.le
    have e : w * (w⁻¹ - 1) = 1 - w := by field_simp
    linarith
  have hc16 : 16 / 25 * D ^ 2 ≤ (D - 1) ^ 2 := by nlinarith
  rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos (pow_pos hD1 2) (pow_pos hx0 2)) hD0]
  have e1 : (10 + x + κ * (-Real.log w)) * (4 * D * w) * D =
      4 * D ^ 2 * (w * (10 + x)) + 4 * D ^ 2 * κ * (w * (-Real.log w)) := by ring
  have e2 : 4 * D ^ 2 * (w * (10 + x)) ≤ 4 * D ^ 2 * (11 * x ^ 2) :=
    mul_le_mul_of_nonneg_left ha (by positivity)
  have e3 : 4 * D ^ 2 * κ * (w * (-Real.log w)) ≤ 4 * D ^ 2 * κ * (x ^ 2 / D) :=
    mul_le_mul_of_nonneg_left hb' (by positivity)
  have e4 : 4 * D ^ 2 * κ * (x ^ 2 / D) = 2 * D * (D - 1) * x ^ 2 := by
    rw [hκ]
    field_simp
    ring
  have h7 : 0 ≤ 2 * D * x ^ 2 := by positivity
  have e5 : 2 * D * (D - 1) * x ^ 2 ≤ 2 * D ^ 2 * x ^ 2 := by
    have : 2 * D * x ^ 2 * (D - 1) ≤ 2 * D * x ^ 2 * D :=
      mul_le_mul_of_nonneg_left (by linarith) h7
    linarith [this]
  have e6 : 64 * D ^ 2 * x ^ 2 ≤ 100 * ((D - 1) ^ 2 * x ^ 2) := by
    have := mul_le_mul_of_nonneg_right hc16 (sq_nonneg x)
    linarith
  have h8 : 0 ≤ D ^ 2 * x ^ 2 := by positivity
  rw [e1]
  linarith

/-- The Hardy quantity of the latitude density far from the origin: for `1 ≤ x₀ ≤ x < √d`,
`T₀(x) log(e⁹/T₀(x)) ∫_{x₀}^x 1/((d - s²) q_d) ≤ 100/d`. -/
theorem baseline {d : ℕ} (hd : 5 ≤ d) (hc1 : 1 / 3 ≤ latDensity d 0)
    (hc2 : latDensity d 0 ≤ 1 / 2) (hqi : Integrable (latDensity d)) {x₀ x : ℝ}
    (hx₀ : 1 ≤ x₀) (hx : x₀ ≤ x) (hxd : x < Real.sqrt d) :
    Lg (∫ s in x..Real.sqrt d, latDensity d s) *
      (∫ s in x₀..x, 1 / (((d : ℝ) - s ^ 2) * latDensity d s)) ≤ 100 / d := by
  have hd5 : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd1' : (d : ℝ) - 1 ≠ 0 := hd1.ne'
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hc0 : 0 < latDensity d 0 := by linarith
  obtain ⟨hT0, hT⟩ := baseline_tail hd hc0 hqi hx0 hxd
  obtain ⟨hJ0, hJ⟩ := baseline_recip hd hc0 (by linarith) hx hxd
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = latDensity d 0 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = 1 - x ^ 2 / (d : ℝ) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = ((d : ℝ) - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = w ^ κ := ⟨_, rfl⟩
  rw [← hc, ← hw, ← hκ, ← hΘ] at hT hJ
  rw [← hc] at hc0 hc1 hc2
  have hw0 : 0 < w := by
    rw [hw]
    exact one_sub_pos_of_lt_sqrt hd0 hx0.le hxd
  have hw1 : w ≤ 1 := by
    rw [hw]
    have : 0 ≤ x ^ 2 / (d : ℝ) := by positivity
    linarith
  have hκ0 : 0 ≤ κ := by
    rw [hκ]
    linarith
  have hΘ0 : 0 < Θ := by
    rw [hΘ]
    exact Real.rpow_pos_of_pos hw0 _
  have hΘ1 : Θ ≤ 1 := by
    rw [hΘ]
    exact Real.rpow_le_one hw0.le hw1 hκ0
  obtain ⟨Tb, hTb⟩ : ∃ Tb : ℝ, Tb = c * ((d : ℝ) / ((d : ℝ) - 1)) * Θ / x := ⟨_, rfl⟩
  rw [← hTb] at hT
  have hTb0 : 0 < Tb := lt_of_lt_of_le hT0 hT
  have hdd : 0 < (d : ℝ) / ((d : ℝ) - 1) := div_pos hd0 hd1
  have hTb1 : Tb ≤ 1 := by
    rw [hTb]
    have h1 : (d : ℝ) / ((d : ℝ) - 1) ≤ 5 / 4 := by
      rw [div_le_iff₀ hd1]
      linarith
    have h2 : c * ((d : ℝ) / ((d : ℝ) - 1)) * Θ ≤ 1 / 2 * (5 / 4) * 1 :=
      mul_le_mul (mul_le_mul hc2 h1 hdd.le (by norm_num)) hΘ1 hΘ0.le (by norm_num)
    rw [div_le_iff₀ hx0]
    linarith
  have h18 : (1 : ℝ) ≤ Real.exp 8 := Real.one_le_exp (by norm_num)
  have h19 : (1 : ℝ) ≤ Real.exp 9 := Real.one_le_exp (by norm_num)
  have hLg1 : Lg (∫ s in x..Real.sqrt d, latDensity d s) ≤ Lg Tb :=
    Lg_mono hT0 hT (hTb1.trans h18)
  have hLg0 : 0 ≤ Lg Tb := Lg_nonneg hTb0 (hTb1.trans h19)
  have hlog : 9 - Real.log Tb ≤ 10 + x + κ * (-Real.log w) := by
    have e1 : Real.log Tb = Real.log c + Real.log ((d : ℝ) / ((d : ℝ) - 1)) +
        κ * Real.log w - Real.log x := by
      rw [hTb, Real.log_div (mul_pos (mul_pos hc0 hdd) hΘ0).ne' hx0.ne',
        Real.log_mul (mul_pos hc0 hdd).ne' hΘ0.ne', Real.log_mul hc0.ne' hdd.ne', hΘ,
        Real.log_rpow hw0]
    have h1 : -Real.log c ≤ 2 := by
      have h4 : Real.log (1 / 3) ≤ Real.log c := Real.log_le_log (by norm_num) hc1
      have h3 : Real.log (3 : ℝ) ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        linarith
      rw [one_div, Real.log_inv] at h4
      linarith
    have h2 : 0 ≤ Real.log ((d : ℝ) / ((d : ℝ) - 1)) :=
      Real.log_nonneg (by rw [le_div_iff₀ hd1]; linarith)
    have h3 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx0
    rw [e1]
    linarith
  have hP : Tb * (4 * w / (c * ((d : ℝ) - 1) * x * Θ)) =
      4 * (d : ℝ) * w / (((d : ℝ) - 1) ^ 2 * x ^ 2) := by
    rw [hTb]
    have hc' : c ≠ 0 := hc0.ne'
    have hΘ' : Θ ≠ 0 := hΘ0.ne'
    field_simp
  have hPpos : 0 ≤ 4 * (d : ℝ) * w / (((d : ℝ) - 1) ^ 2 * x ^ 2) := by positivity
  have hfin := baseline_arith hd5 hx1 hw0 hw1 (by rw [hw]; ring) hκ
  calc Lg (∫ s in x..Real.sqrt d, latDensity d s) *
        (∫ s in x₀..x, 1 / (((d : ℝ) - s ^ 2) * latDensity d s))
      ≤ Lg Tb * (4 * w / (c * ((d : ℝ) - 1) * x * Θ)) := mul_le_mul hLg1 hJ hJ0 hLg0
    _ = (9 - Real.log Tb) * (4 * (d : ℝ) * w / (((d : ℝ) - 1) ^ 2 * x ^ 2)) := by
        unfold Lg
        rw [← hP]
        ring
    _ ≤ (10 + x + κ * (-Real.log w)) * (4 * (d : ℝ) * w / (((d : ℝ) - 1) ^ 2 * x ^ 2)) :=
        mul_le_mul_of_nonneg_right hlog hPpos
    _ ≤ 100 / d := hfin

end HardyTools

/-! ### The Hardy quantity of the tilted latitude law -/

section HardyQuantity

theorem sharpHinge_of_ge {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) :
    sharpHinge t s = 2 * t * ((s - t) - max (s - 3 * t) 0) := by
  unfold sharpHinge
  rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]

theorem sharpHinge_le {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) : sharpHinge t s ≤ 2 * t * (s - t) := by
  rw [sharpHinge_of_ge ht hs]
  have h : 0 ≤ max (s - 3 * t) 0 := le_max_right _ _
  have h2 : 0 ≤ 2 * t * max (s - 3 * t) 0 := mul_nonneg (by linarith) h
  linarith

theorem sharpHinge_mid {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) (hs3 : s ≤ 3 * t) :
    sharpHinge t s = 2 * t * (s - t) := by
  rw [sharpHinge_of_ge ht hs, max_eq_right (by linarith)]
  ring

theorem sharpHinge_far {t s : ℝ} (ht : 0 < t) (hs3 : 3 * t ≤ s) : sharpHinge t s = 4 * t ^ 2 := by
  rw [sharpHinge_of_ge ht (by linarith), max_eq_left (by linarith)]
  ring

theorem sqrt_two_pi_bounds :
    (202 / 100 : ℝ) ≤ Real.sqrt (2 * Real.pi) ∧ Real.sqrt (2 * Real.pi) ≤ 297 / 100 := by
  constructor
  · rw [Real.le_sqrt' (by norm_num)]
    nlinarith [Real.pi_gt_three]
  · rw [Real.sqrt_le_iff]
    constructor
    · norm_num
    · nlinarith [Real.pi_le_four]

theorem latDensity_even (d : ℕ) (s : ℝ) : latDensity d (-s) = latDensity d s := by
  unfold latDensity
  rw [abs_neg, neg_sq]

theorem latDensity_pos {d : ℕ} (hd : 1 ≤ d) (hc0 : 0 < latDensity d 0) {s : ℝ}
    (hs : |s| < Real.sqrt d) : 0 < latDensity d s := by
  rw [latDensity_eq_mul hd hs]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h : 0 < 1 - s ^ 2 / (d : ℝ) := by
    rw [sub_pos, div_lt_one hd0]
    exact sq_lt_of_abs_lt_sqrt hd0.le hs
  exact mul_pos hc0 (Real.rpow_pos_of_pos h _)

theorem continuousOn_latDensity {d : ℕ} (hd : 1 ≤ d) :
    ContinuousOn (latDensity d) (Set.Ioo (-Real.sqrt d) (Real.sqrt d)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ContinuousOn.congr
    (f := fun s : ℝ => latDensity d 0 * (1 - s ^ 2 / (d : ℝ)) ^ (((d : ℝ) - 3) / 2)) ?_ ?_
  · refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) fun s hs => Or.inl ?_)
    have h1 : |s| < Real.sqrt d := abs_lt.mpr hs
    have h2 : s ^ 2 / (d : ℝ) < 1 := (div_lt_one hd0).mpr (sq_lt_of_abs_lt_sqrt hd0.le h1)
    linarith
  · intro s hs
    exact latDensity_eq_mul hd (abs_lt.mpr hs)

/-- The unnormalized tilted density of the latitude, `e^{β h_t(s)} q_d(s)`. -/
noncomputable def tw (ϱ : ℝ → ℝ) (d : ℕ) (t β s : ℝ) : ℝ :=
  Real.exp (β * hinge ϱ t s) * latDensity d s

/-- The reciprocal weight `1 / ((d - s²) e^{β h_t(s)} q_d(s))`. -/
noncomputable def rc (ϱ : ℝ → ℝ) (d : ℕ) (t β s : ℝ) : ℝ :=
  1 / (((d : ℝ) - s ^ 2) * tw ϱ d t β s)

/-- The tail `T_β(x) = ∫_x^{√d} e^{β h_t} q_d`. -/
noncomputable def Tb (ϱ : ℝ → ℝ) (d : ℕ) (t β x : ℝ) : ℝ :=
  ∫ s in x..Real.sqrt d, tw ϱ d t β s

/-- The resistance `J_β(x) = ∫_0^x 1 / ((d - s²) e^{β h_t} q_d)`. -/
noncomputable def Jb (ϱ : ℝ → ℝ) (d : ℕ) (t β x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, rc ϱ d t β s

/-- The data used in the estimate of the Hardy quantity. -/
structure HQ (ϱ : ℝ → ℝ) (d : ℕ) (t β C17 : ℝ) : Prop where
  ht : 4 ≤ t
  hβ0 : 0 ≤ β
  hβ1 : β ≤ 1
  hd : 18 * t ^ 2 ≤ (d : ℝ)
  cont : Continuous (hinge ϱ t)
  even : ∀ s, hinge ϱ t (-s) = hinge ϱ t s
  range : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2
  near : ∀ s, |hinge ϱ t s - sharpHinge t s| ≤ 2 * eta
  q_up : ∀ s, latDensity d s ≤ Real.exp (5 / d) * phi s
  q_lo : ∀ s, |s| ≤ 3 * t → 0.99 * phi s ≤ latDensity d s ∧ latDensity d s ≤ 1.01 * phi s
  qi : Integrable (latDensity d)
  q1 : ∫ s, latDensity d s = 1
  hZ : angZ ϱ d t β ≤ 3.1
  h17a : ∀ M : ℝ, 1 ≤ M →
    ∫ y in (0 : ℝ)..M, Real.exp (y ^ 2 / 2) ≤ 2 * Real.exp (M ^ 2 / 2) / M
  hC17 : 0 < C17
  h17b : ∀ t : ℝ, 4 ≤ t → ∀ ym : ℝ, -t ≤ ym → ym ≤ t → ∀ yp : ℝ, ym ≤ yp →
    (∫ s in Set.Ioi yp, phi s) *
        (1 + (t ^ 2 - ym ^ 2) / 2 + Real.log (1 / ∫ s in Set.Ioi yp, phi s)) *
        (∫ y in ym..yp, Real.exp (y ^ 2 / 2)) ≤ C17 * (Real.exp (t ^ 2 / 2) / t)

variable {ϱ : ℝ → ℝ} {d : ℕ} {t β C17 : ℝ}

theorem eta_pos : (0 : ℝ) < eta := by
  unfold eta
  norm_num

theorem HQ.t_pos (H : HQ ϱ d t β C17) : 0 < t := by linarith [H.ht]

theorem HQ.d_ge (H : HQ ϱ d t β C17) : (288 : ℝ) ≤ d := by nlinarith [H.ht, H.hd]

theorem HQ.d_pos (H : HQ ϱ d t β C17) : (0 : ℝ) < d := by linarith [H.d_ge]

theorem HQ.d_nat (H : HQ ϱ d t β C17) : 5 ≤ d := by
  have h : (5 : ℝ) ≤ d := by linarith [H.d_ge]
  exact_mod_cast h

theorem HQ.three_t_lt (H : HQ ϱ d t β C17) : 3 * t < Real.sqrt d := by
  rw [Real.lt_sqrt (by linarith [H.t_pos])]
  nlinarith [H.hd, H.t_pos]

theorem HQ.sqrt_pos (H : HQ ϱ d t β C17) : 0 < Real.sqrt d := Real.sqrt_pos.mpr H.d_pos

theorem HQ.h_nonneg (H : HQ ϱ d t β C17) (s : ℝ) : 0 ≤ β * hinge ϱ t s :=
  mul_nonneg H.hβ0 (H.range s).1

theorem HQ.h_top (H : HQ ϱ d t β C17) (s : ℝ) : β * hinge ϱ t s ≤ 4 * β * t ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (H.range s).2 H.hβ0
  linarith

theorem HQ.beta_eta (H : HQ ϱ d t β C17) : β * (2 * eta) ≤ 2 * eta := by
  have h := mul_le_mul_of_nonneg_right H.hβ1 (by linarith [eta_pos] : (0 : ℝ) ≤ 2 * eta)
  linarith

theorem HQ.h_up (H : HQ ϱ d t β C17) {s : ℝ} (hs : t ≤ s) :
    β * hinge ϱ t s ≤ 2 * β * t * (s - t) + 2 * eta := by
  have h1 := (abs_le.mp (H.near s)).2
  have h2 := sharpHinge_le H.t_pos hs
  have h3 : hinge ϱ t s ≤ 2 * t * (s - t) + 2 * eta := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 H.hβ0
  have h5 := H.beta_eta
  calc β * hinge ϱ t s ≤ β * (2 * t * (s - t) + 2 * eta) := h4
    _ = 2 * β * t * (s - t) + β * (2 * eta) := by ring
    _ ≤ 2 * β * t * (s - t) + 2 * eta := by linarith

theorem HQ.h_mid (H : HQ ϱ d t β C17) {s : ℝ} (hs : t ≤ s) (hs3 : s ≤ 3 * t) :
    2 * β * t * (s - t) - 2 * eta ≤ β * hinge ϱ t s := by
  have h1 := (abs_le.mp (H.near s)).1
  have h2 := sharpHinge_mid H.t_pos hs hs3
  have h3 : 2 * t * (s - t) - 2 * eta ≤ hinge ϱ t s := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 H.hβ0
  have h5 := H.beta_eta
  calc 2 * β * t * (s - t) - 2 * eta ≤ 2 * β * t * (s - t) - β * (2 * eta) := by linarith
    _ = β * (2 * t * (s - t) - 2 * eta) := by ring
    _ ≤ β * hinge ϱ t s := h4

theorem HQ.h_far (H : HQ ϱ d t β C17) {s : ℝ} (hs3 : 3 * t ≤ s) :
    4 * β * t ^ 2 - 2 * eta ≤ β * hinge ϱ t s := by
  have h1 := (abs_le.mp (H.near s)).1
  have h2 := sharpHinge_far H.t_pos hs3
  have h3 : 4 * t ^ 2 - 2 * eta ≤ hinge ϱ t s := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 H.hβ0
  have h5 := H.beta_eta
  calc 4 * β * t ^ 2 - 2 * eta ≤ 4 * β * t ^ 2 - β * (2 * eta) := by linarith
    _ = β * (4 * t ^ 2 - 2 * eta) := by ring
    _ ≤ β * hinge ϱ t s := h4

theorem HQ.c0 (H : HQ ϱ d t β C17) : 1 / 3 ≤ latDensity d 0 ∧ latDensity d 0 ≤ 1 / 2 := by
  have h := H.q_lo 0 (by rw [abs_zero]; linarith [H.t_pos])
  have hphi : phi 0 = 1 / Real.sqrt (2 * Real.pi) := by
    unfold phi
    simp
  obtain ⟨h1, h2⟩ := sqrt_two_pi_bounds
  rw [hphi] at h
  generalize Real.sqrt (2 * Real.pi) = r at h h1 h2
  have hr : 0 < r := by linarith
  have e1 : (1 : ℝ) / 3 ≤ 0.99 * (1 / r) := by
    rw [mul_one_div, le_div_iff₀ hr]
    norm_num
    linarith
  have e2 : (1.01 : ℝ) * (1 / r) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ hr]
    norm_num
    linarith
  exact ⟨e1.trans h.1, h.2.trans e2⟩

theorem HQ.q_nonneg (H : HQ ϱ d t β C17) (s : ℝ) : 0 ≤ latDensity d s :=
  latDensity_nonneg (by have := H.d_nat; omega) s

theorem HQ.q_pos (H : HQ ϱ d t β C17) {s : ℝ} (hs : |s| < Real.sqrt d) : 0 < latDensity d s :=
  latDensity_pos (by have := H.d_nat; omega) (by linarith [H.c0.1]) hs

theorem HQ.tw_nonneg (H : HQ ϱ d t β C17) (s : ℝ) : 0 ≤ tw ϱ d t β s :=
  mul_nonneg (Real.exp_pos _).le (H.q_nonneg s)

theorem HQ.tw_pos (H : HQ ϱ d t β C17) {s : ℝ} (hs : |s| < Real.sqrt d) : 0 < tw ϱ d t β s :=
  mul_pos (Real.exp_pos _) (H.q_pos hs)

theorem HQ.continuousOn_tw (H : HQ ϱ d t β C17) :
    ContinuousOn (tw ϱ d t β) (Set.Ioo (-Real.sqrt d) (Real.sqrt d)) :=
  (Real.continuous_exp.comp (continuous_const.mul H.cont)).continuousOn.mul
    (continuousOn_latDensity (by have := H.d_nat; omega))

theorem HQ.BM_exp (H : HQ ϱ d t β C17) : BM (fun s : ℝ => Real.exp (β * hinge ϱ t s)) := by
  have h0 : BM (hinge ϱ t) := ⟨H.cont.measurable, 4 * t ^ 2, fun s => by
    rw [abs_of_nonneg (H.range s).1]
    exact (H.range s).2⟩
  exact h0.comp (φ := fun y => Real.exp (β * y)) (by fun_prop)

theorem HQ.integrable_tw (H : HQ ϱ d t β C17) : Integrable (tw ϱ d t β) :=
  H.BM_exp.mul_integrable H.qi

theorem HQ.integral_tw (_H : HQ ϱ d t β C17) : ∫ s, tw ϱ d t β s = angZ ϱ d t β := rfl

theorem HQ.mem_Ioo (H : HQ ϱ d t β C17) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < Real.sqrt d) :
    |s| < Real.sqrt d := by
  have := H.sqrt_pos
  rwa [abs_of_nonneg hs0]

theorem HQ.den_pos (H : HQ ϱ d t β C17) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < Real.sqrt d) :
    0 < ((d : ℝ) - s ^ 2) * tw ϱ d t β s := by
  have h1 : s ^ 2 < d := sq_lt_of_lt_sqrt H.d_pos.le hs0 hs
  exact mul_pos (by linarith) (H.tw_pos (H.mem_Ioo hs0 hs))

theorem HQ.rc_nonneg (H : HQ ϱ d t β C17) {s : ℝ} (hs0 : 0 ≤ s) (hs : s < Real.sqrt d) :
    0 ≤ rc ϱ d t β s :=
  one_div_nonneg.mpr (H.den_pos hs0 hs).le

theorem HQ.rc_intervalIntegrable (H : HQ ϱ d t β C17) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b < Real.sqrt d) : IntervalIntegrable (rc ϱ d t β) volume a b := by
  refine ContinuousOn.intervalIntegrable_of_Icc hab ?_
  have hsub : Set.Icc a b ⊆ Set.Ioo (-Real.sqrt d) (Real.sqrt d) := fun s hs =>
    ⟨by linarith [hs.1, H.sqrt_pos], lt_of_le_of_lt hs.2 hb⟩
  unfold rc
  refine continuousOn_const.div ((by fun_prop : Continuous fun s : ℝ => (d : ℝ) - s ^ 2).continuousOn.mul
    (H.continuousOn_tw.mono hsub)) fun s hs => ?_
  exact (H.den_pos (by linarith [hs.1]) (lt_of_le_of_lt hs.2 hb)).ne'

theorem HQ.tw_intervalIntegrable (H : HQ ϱ d t β C17) (a b : ℝ) :
    IntervalIntegrable (tw ϱ d t β) volume a b := H.integrable_tw.intervalIntegrable

theorem HQ.Tb_pos (H : HQ ϱ d t β C17) {x : ℝ} (hx0 : 0 ≤ x) (hxd : x < Real.sqrt d) :
    0 < Tb ϱ d t β x := by
  unfold Tb
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (H.tw_intervalIntegrable _ _)
    (fun s hs => ?_) hxd
  exact H.tw_pos (H.mem_Ioo (by linarith [hs.1]) hs.2)

theorem HQ.Tb_le (H : HQ ϱ d t β C17) {x : ℝ} (hxd : x ≤ Real.sqrt d) :
    Tb ϱ d t β x ≤ 3.1 := by
  unfold Tb
  rw [intervalIntegral.integral_of_le hxd]
  refine le_trans (setIntegral_le_integral H.integrable_tw
    (Filter.Eventually.of_forall H.tw_nonneg)) ?_
  rw [H.integral_tw]
  exact H.hZ

theorem HQ.Tb_anti (H : HQ ϱ d t β C17) {x y : ℝ} (hxy : x ≤ y) :
    Tb ϱ d t β y ≤ Tb ϱ d t β x := by
  unfold Tb
  have e := intervalIntegral.integral_add_adjacent_intervals
    (H.tw_intervalIntegrable x y) (H.tw_intervalIntegrable y (Real.sqrt d))
  have h : 0 ≤ ∫ s in x..y, tw ϱ d t β s :=
    intervalIntegral.integral_nonneg hxy fun s _ => H.tw_nonneg s
  linarith

theorem nine_le_exp_eight : (9 : ℝ) ≤ Real.exp 8 := by
  have := Real.add_one_le_exp (8 : ℝ)
  linarith

theorem HQ.Lg_Tb_le (H : HQ ϱ d t β C17) {x : ℝ} (hx0 : 0 ≤ x) (hxd : x < Real.sqrt d) :
    Lg (Tb ϱ d t β x) ≤ 28 := by
  have h1 := Lg_mono (H.Tb_pos hx0 hxd) (H.Tb_le hxd.le) (by linarith [nine_le_exp_eight])
  have h2 : Lg (3.1 : ℝ) ≤ 28 := by
    unfold Lg
    have h3 : 0 ≤ Real.log (3.1 : ℝ) := Real.log_nonneg (by norm_num)
    nlinarith
  exact h1.trans h2

theorem HQ.Jb_split (H : HQ ϱ d t β C17) {x₀ x : ℝ} (h0 : 0 ≤ x₀) (h : x₀ ≤ x)
    (hxd : x < Real.sqrt d) :
    Jb ϱ d t β x = Jb ϱ d t β x₀ + ∫ s in x₀..x, rc ϱ d t β s := by
  unfold Jb
  exact (intervalIntegral.integral_add_adjacent_intervals
    (H.rc_intervalIntegrable le_rfl h0 (lt_of_le_of_lt h hxd))
    (H.rc_intervalIntegrable h0 h hxd)).symm

theorem HQ.rc_integral_nonneg (H : HQ ϱ d t β C17) {x₀ x : ℝ} (h0 : 0 ≤ x₀) (h : x₀ ≤ x)
    (hxd : x < Real.sqrt d) : 0 ≤ ∫ s in x₀..x, rc ϱ d t β s :=
  intervalIntegral.integral_nonneg h fun s hs =>
    H.rc_nonneg (by linarith [hs.1]) (lt_of_le_of_lt hs.2 hxd)

theorem HQ.Jb_nonneg (H : HQ ϱ d t β C17) {x : ℝ} (hx0 : 0 ≤ x) (hxd : x < Real.sqrt d) :
    0 ≤ Jb ϱ d t β x := H.rc_integral_nonneg le_rfl hx0 hxd

theorem rc_aux {D S F1 F2 E1 E2 r q : ℝ} (hD : 0 < D) (hS : D / 2 ≤ S) (hF1 : 0 < F1)
    (hF2 : 0 < F2) (hF : F1 * F2 = 1) (hE1 : 0 < E1) (hE2 : 0 < E2) (hE : E1 * E2 = 1)
    (hr0 : 0 < r) (hr : r ≤ 297 / 100) (hq : 99 / 100 * (E2 / r) ≤ q) :
    1 / (S * (F1 * q)) ≤ 6 / D * (E1 * F2) := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hS0 : 0 < S := by linarith
  have hD' : D ≠ 0 := hD.ne'
  have hr' : r ≠ 0 := hr0.ne'
  rw [div_le_iff₀ (by positivity)]
  have h1 : D / 2 * (F1 * (99 / 100 * (E2 / r))) ≤ S * (F1 * q) :=
    mul_le_mul hS (mul_le_mul_of_nonneg_left hq hF1.le) (by positivity) hS0.le
  have h2 : 6 / D * (E1 * F2) * (D / 2 * (F1 * (99 / 100 * (E2 / r)))) =
      297 / 100 / r * ((E1 * E2) * (F1 * F2)) := by
    field_simp
    ring
  have h3 : 1 ≤ 297 / 100 / r := by
    rw [le_div_iff₀ hr0]
    linarith
  calc (1 : ℝ) ≤ 297 / 100 / r * ((E1 * E2) * (F1 * F2)) := by
        rw [hE, hF]
        linarith
    _ = 6 / D * (E1 * F2) * (D / 2 * (F1 * (99 / 100 * (E2 / r)))) := h2.symm
    _ ≤ 6 / D * (E1 * F2) * (S * (F1 * q)) := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The reciprocal weight on `[0, 3t]`. -/
theorem HQ.rc_le (H : HQ ϱ d t β C17) {s : ℝ} (hs0 : 0 ≤ s) (hs3 : s ≤ 3 * t) :
    rc ϱ d t β s ≤ 6 / d * (Real.exp (s ^ 2 / 2) * Real.exp (-(β * hinge ϱ t s))) := by
  obtain ⟨-, hr⟩ := sqrt_two_pi_bounds
  have hr0 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 ≤ 9 * t ^ 2 := by nlinarith [H.t_pos]
  have hds : (d : ℝ) / 2 ≤ d - s ^ 2 := by linarith [H.hd]
  have hq := (H.q_lo s (by rw [abs_of_nonneg hs0]; exact hs3)).1
  have hphi : phi s = Real.exp (-(s ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := by
    unfold phi
    rw [neg_div]
  rw [hphi] at hq
  have hq' : 99 / 100 * (Real.exp (-(s ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) ≤ latDensity d s := by
    norm_num at hq ⊢
    linarith
  have hF : Real.exp (β * hinge ϱ t s) * Real.exp (-(β * hinge ϱ t s)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hE : Real.exp (s ^ 2 / 2) * Real.exp (-(s ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  exact rc_aux H.d_pos hds (Real.exp_pos _) (Real.exp_pos _) hF (Real.exp_pos _) (Real.exp_pos _)
    hE hr0 hr hq'

/-- The resistance up to the kink of the hinge. -/
theorem HQ.Jb_near (H : HQ ϱ d t β C17) {x : ℝ} (hx0 : 0 ≤ x) (hxt : x ≤ t) :
    Jb ϱ d t β x ≤ 12 / d * (Real.exp (t ^ 2 / 2) / t) := by
  have ht := H.t_pos
  have hd0 := H.d_pos
  have h3 := H.three_t_lt
  have hcE : Continuous fun s : ℝ => Real.exp (s ^ 2 / 2) := by fun_prop
  have hcE' : Continuous fun s : ℝ => 6 / (d : ℝ) * Real.exp (s ^ 2 / 2) := by fun_prop
  have h1 : Jb ϱ d t β x ≤ ∫ s in (0 : ℝ)..x, 6 / (d : ℝ) * Real.exp (s ^ 2 / 2) := by
    unfold Jb
    refine intervalIntegral.integral_mono_on hx0
      (H.rc_intervalIntegrable le_rfl hx0 (by linarith)) (hcE'.intervalIntegrable _ _)
      fun s hs => ?_
    have h := H.rc_le hs.1 (by linarith [hs.2])
    have h2 : Real.exp (-(β * hinge ϱ t s)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      linarith [H.h_nonneg s]
    have h4 : Real.exp (s ^ 2 / 2) * Real.exp (-(β * hinge ϱ t s)) ≤ Real.exp (s ^ 2 / 2) :=
      mul_le_of_le_one_right (Real.exp_pos _).le h2
    calc rc ϱ d t β s ≤ 6 / d * (Real.exp (s ^ 2 / 2) * Real.exp (-(β * hinge ϱ t s))) := h
      _ ≤ 6 / d * Real.exp (s ^ 2 / 2) := mul_le_mul_of_nonneg_left h4 (by positivity)
  rw [intervalIntegral.integral_const_mul] at h1
  have h2 : ∫ s in (0 : ℝ)..x, Real.exp (s ^ 2 / 2) ≤ ∫ s in (0 : ℝ)..t, Real.exp (s ^ 2 / 2) := by
    have e := intervalIntegral.integral_add_adjacent_intervals
      (hcE.intervalIntegrable (μ := volume) 0 x) (hcE.intervalIntegrable (μ := volume) x t)
    have h5 : 0 ≤ ∫ s in x..t, Real.exp (s ^ 2 / 2) :=
      intervalIntegral.integral_nonneg hxt fun s _ => (Real.exp_pos _).le
    linarith
  have h4 := H.h17a t (by linarith [H.ht])
  calc Jb ϱ d t β x ≤ 6 / d * ∫ s in (0 : ℝ)..x, Real.exp (s ^ 2 / 2) := h1
    _ ≤ 6 / d * (2 * Real.exp (t ^ 2 / 2) / t) :=
        mul_le_mul_of_nonneg_left (h2.trans h4) (by positivity)
    _ = 12 / d * (Real.exp (t ^ 2 / 2) / t) := by ring

/-- The resistance across the linear part of the hinge. -/
theorem HQ.rc_mid_integral (H : HQ ϱ d t β C17) {x : ℝ} (hxt : t ≤ x) (hx3 : x ≤ 3 * t) :
    ∫ s in t..x, rc ϱ d t β s ≤
      6 * Real.exp (2 * eta) / d * (Real.exp (2 * β * (1 - β) * t ^ 2) *
        ∫ y in (t - 2 * β * t)..(x - 2 * β * t), Real.exp (y ^ 2 / 2)) := by
  have ht := H.t_pos
  have hd0 := H.d_pos
  have hcE : Continuous fun s : ℝ => 6 * Real.exp (2 * eta) / (d : ℝ) *
      (Real.exp (2 * β * (1 - β) * t ^ 2) * Real.exp ((s - 2 * β * t) ^ 2 / 2)) := by fun_prop
  have h1 : ∫ s in t..x, rc ϱ d t β s ≤ ∫ s in t..x, 6 * Real.exp (2 * eta) / (d : ℝ) *
      (Real.exp (2 * β * (1 - β) * t ^ 2) * Real.exp ((s - 2 * β * t) ^ 2 / 2)) := by
    refine intervalIntegral.integral_mono_on hxt
      (H.rc_intervalIntegrable ht.le hxt (lt_of_le_of_lt hx3 H.three_t_lt))
      (hcE.intervalIntegrable _ _) fun s hs => ?_
    have h := H.rc_le (s := s) (by linarith [hs.1]) (by linarith [hs.2])
    have hm := H.h_mid hs.1 (by linarith [hs.2])
    have h2 : Real.exp (s ^ 2 / 2) * Real.exp (-(β * hinge ϱ t s)) ≤
        Real.exp (2 * eta) * (Real.exp (2 * β * (1 - β) * t ^ 2) *
          Real.exp ((s - 2 * β * t) ^ 2 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have e : 2 * eta + (2 * β * (1 - β) * t ^ 2 + (s - 2 * β * t) ^ 2 / 2) =
          s ^ 2 / 2 - (2 * β * t * (s - t) - 2 * eta) := by ring
      rw [e]
      linarith
    calc rc ϱ d t β s ≤ 6 / d * (Real.exp (s ^ 2 / 2) * Real.exp (-(β * hinge ϱ t s))) := h
      _ ≤ 6 / d * (Real.exp (2 * eta) * (Real.exp (2 * β * (1 - β) * t ^ 2) *
          Real.exp ((s - 2 * β * t) ^ 2 / 2))) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have e : ∫ s in t..x, Real.exp ((s - 2 * β * t) ^ 2 / 2) =
      ∫ y in (t - 2 * β * t)..(x - 2 * β * t), Real.exp (y ^ 2 / 2) :=
    intervalIntegral.integral_comp_sub_right (fun y => Real.exp (y ^ 2 / 2)) (2 * β * t)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, e] at h1
  exact h1

/-- The tail beyond the kink of the hinge. -/
theorem HQ.Tb_mid (H : HQ ϱ d t β C17) {x : ℝ} (hxt : t ≤ x) (hxd : x ≤ Real.sqrt d) :
    Tb ϱ d t β x ≤ Real.exp (2 * eta + 5 / d) * (Real.exp (-(2 * β * (1 - β) * t ^ 2)) *
      ∫ s in Set.Ioi (x - 2 * β * t), phi s) := by
  have hG : Integrable (fun s : ℝ => Real.exp (2 * eta + 5 / d) *
      (Real.exp (-(2 * β * (1 - β) * t ^ 2)) * phi (s - 2 * β * t))) :=
    ((integrable_phi.comp_sub_right (2 * β * t)).const_mul _).const_mul _
  have h := intervalIntegral_le_Ioi hxd (H.tw_intervalIntegrable _ _) hG
    (fun s => mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (phi_pos _).le))
    (fun s hs => ?_)
  · rw [integral_const_mul, integral_const_mul, integral_Ioi_phi_sub] at h
    exact h
  · have hs1 : t ≤ s := le_trans hxt hs.1
    have h1 : Real.exp (β * hinge ϱ t s) ≤ Real.exp (2 * β * t * (s - t) + 2 * eta) :=
      Real.exp_le_exp.mpr (H.h_up hs1)
    have h2 := H.q_up s
    have h3 : tw ϱ d t β s ≤
        Real.exp (2 * β * t * (s - t) + 2 * eta) * (Real.exp (5 / d) * phi s) :=
      mul_le_mul h1 h2 (H.q_nonneg s) (Real.exp_pos _).le
    have e : Real.exp (2 * β * t * (s - t) + 2 * eta) * (Real.exp (5 / d) * phi s) =
        Real.exp (2 * eta + 5 / d) * (Real.exp (-(2 * β * (1 - β) * t ^ 2)) *
          phi (s - 2 * β * t)) := by
      rw [← exp_mul_phi, Real.exp_add, Real.exp_add]
      ring
    rw [e] at h3
    exact h3

theorem tail_phi_pos (y : ℝ) : 0 < ∫ s in Set.Ioi y, phi s := by
  have h1 : 0 < ∫ s in y..(y + 1), phi s :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (continuous_phi.intervalIntegrable _ _)
      (fun s _ => phi_pos s) (by linarith)
  exact lt_of_lt_of_le h1 (intervalIntegral_le_Ioi (by linarith)
    (continuous_phi.intervalIntegrable _ _) integrable_phi (fun s => (phi_pos s).le)
    (fun s _ => le_rfl))

theorem tail_phi_le_one (y : ℝ) : ∫ s in Set.Ioi y, phi s ≤ 1 := by
  have h := setIntegral_le_integral (s := Set.Ioi y) integrable_phi
    (Filter.Eventually.of_forall fun s => (phi_pos s).le)
  rwa [integral_phi] at h

theorem one_le_exp_div (H : HQ ϱ d t β C17) : 1 ≤ Real.exp (t ^ 2 / 2) / t := by
  rw [le_div_iff₀ H.t_pos]
  have h := Real.add_one_le_exp (t ^ 2 / 2)
  nlinarith [sq_nonneg (t - 1)]

theorem mid_arith {LgT Jt Jm E dd eA e2 eD emD PQ I C : ℝ} (hd : 0 < dd)
    (hL28 : LgT ≤ 28) (hL : LgT ≤ eA * (9 * (emD * PQ)))
    (hJt0 : 0 ≤ Jt) (hJt : Jt ≤ 12 / dd * E) (hJm0 : 0 ≤ Jm)
    (hJm : Jm ≤ 6 * e2 / dd * (eD * I)) (heA : 0 < eA) (he2 : 0 < e2)
    (heD : 0 < eD) (hemD : 0 < emD) (hDD : emD * eD = 1) (hA2 : eA * e2 ≤ 3) (hPQ : 0 ≤ PQ)
    (hI : 0 ≤ I) (h17 : PQ * I ≤ C * E) :
    LgT * (Jt + Jm) ≤ (336 + 162 * C) / dd * E := by
  have h1 : LgT * Jt ≤ 28 * (12 / dd * E) := mul_le_mul hL28 hJt hJt0 (by norm_num)
  have h2 : LgT * Jm ≤ eA * (9 * (emD * PQ)) * (6 * e2 / dd * (eD * I)) :=
    mul_le_mul hL hJm hJm0 (by positivity)
  have e : eA * (9 * (emD * PQ)) * (6 * e2 / dd * (eD * I)) =
      54 / dd * ((eA * e2) * ((emD * eD) * (PQ * I))) := by
    field_simp
    ring
  have h3 : (eA * e2) * ((emD * eD) * (PQ * I)) ≤ 3 * (C * E) := by
    rw [hDD, one_mul]
    have hPQI : 0 ≤ PQ * I := mul_nonneg hPQ hI
    calc eA * e2 * (PQ * I) ≤ 3 * (PQ * I) := mul_le_mul_of_nonneg_right hA2 hPQI
      _ ≤ 3 * (C * E) := mul_le_mul_of_nonneg_left h17 (by norm_num)
  have h4 : 54 / dd * ((eA * e2) * ((emD * eD) * (PQ * I))) ≤ 54 / dd * (3 * (C * E)) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  calc LgT * (Jt + Jm) = LgT * Jt + LgT * Jm := by ring
    _ ≤ 28 * (12 / dd * E) + 54 / dd * (3 * (C * E)) := by linarith
    _ = (336 + 162 * C) / dd * E := by ring

/-- The Hardy quantity on the linear part of the hinge. -/
theorem HQ.hardy_mid (H : HQ ϱ d t β C17) {x : ℝ} (hxt : t ≤ x) (hx3 : x ≤ 3 * t) :
    Lg (Tb ϱ d t β x) * Jb ϱ d t β x ≤
      (336 + 162 * C17) / d * (Real.exp (t ^ 2 / 2) / t) := by
  have ht := H.t_pos
  have hd0 := H.d_pos
  have hx0 : 0 ≤ x := by linarith
  have hxd : x < Real.sqrt d := lt_of_le_of_lt hx3 H.three_t_lt
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∫ s in Set.Ioi (x - 2 * β * t), phi s := ⟨_, rfl⟩
  have hP0 : 0 < P := by
    rw [hP]
    exact tail_phi_pos _
  have hP1 : P ≤ 1 := by
    rw [hP]
    exact tail_phi_le_one _
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 2 * β * (1 - β) * t ^ 2 := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by
    rw [hδ]
    nlinarith [mul_nonneg (mul_nonneg H.hβ0 (sub_nonneg.mpr H.hβ1)) (sq_nonneg t)]
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ y in (t - 2 * β * t)..(x - 2 * β * t), Real.exp (y ^ 2 / 2) :=
    ⟨_, rfl⟩
  have hI0 : 0 ≤ I := by
    rw [hI]
    exact intervalIntegral.integral_nonneg (by linarith) fun s _ => (Real.exp_pos _).le
  have hT := H.Tb_mid hxt hxd.le
  rw [← hP, ← hδ] at hT
  have hA0 : 0 ≤ 2 * eta + 5 / (d : ℝ) := by
    have := eta_pos
    positivity
  have hA1 : 2 * eta + 5 / (d : ℝ) + 2 * eta ≤ 1 := by
    have h5 : 5 / (d : ℝ) ≤ 5 / 288 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) H.d_ge
    unfold eta
    linarith
  have hv0 : 0 < Real.exp (-δ) * P := mul_pos (Real.exp_pos _) hP0
  have hv1 : Real.exp (-δ) * P ≤ 1 := by
    have h1 : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-δ) * P ≤ 1 * 1 := mul_le_mul h1 hP1 hP0.le (by norm_num)
      _ = 1 := one_mul 1
  have he8 : Real.exp (2 * eta + 5 / (d : ℝ)) * (Real.exp (-δ) * P) ≤ Real.exp 8 := by
    have h1 : Real.exp (2 * eta + 5 / (d : ℝ)) ≤ Real.exp 8 :=
      Real.exp_le_exp.mpr (by linarith [eta_pos])
    calc Real.exp (2 * eta + 5 / (d : ℝ)) * (Real.exp (-δ) * P)
        ≤ Real.exp 8 * 1 := mul_le_mul h1 hv1 hv0.le (Real.exp_pos _).le
      _ = Real.exp 8 := mul_one _
  have hLg1 : Lg (Tb ϱ d t β x) ≤ Real.exp (2 * eta + 5 / (d : ℝ)) * Lg (Real.exp (-δ) * P) :=
    (Lg_mono (H.Tb_pos hx0 hxd) hT he8).trans (Lg_exp_mul hA0 hv0)
  have hlogP : Real.log (1 / P) = -Real.log P := by
    rw [one_div, Real.log_inv]
  have hlogP0 : 0 ≤ Real.log (1 / P) := by
    rw [hlogP]
    have := Real.log_nonpos hP0.le hP1
    linarith
  have hLg2 : Lg (Real.exp (-δ) * P) ≤ 9 * (Real.exp (-δ) * (P * (1 + δ + Real.log (1 / P)))) := by
    unfold Lg
    rw [Real.log_mul (Real.exp_pos _).ne' hP0.ne', Real.log_exp, hlogP]
    have h1 : 9 - (-δ + Real.log P) ≤ 9 * (1 + δ + -Real.log P) := by
      rw [hlogP] at hlogP0
      linarith
    calc Real.exp (-δ) * P * (9 - (-δ + Real.log P))
        ≤ Real.exp (-δ) * P * (9 * (1 + δ + -Real.log P)) :=
          mul_le_mul_of_nonneg_left h1 hv0.le
      _ = 9 * (Real.exp (-δ) * (P * (1 + δ + -Real.log P))) := by ring
  have hLg : Lg (Tb ϱ d t β x) ≤ Real.exp (2 * eta + 5 / (d : ℝ)) *
      (9 * (Real.exp (-δ) * (P * (1 + δ + Real.log (1 / P))))) :=
    hLg1.trans (mul_le_mul_of_nonneg_left hLg2 (Real.exp_pos _).le)
  have hJm := H.rc_mid_integral hxt hx3
  rw [← hI, ← hδ] at hJm
  have h17 := H.h17b t H.ht (t - 2 * β * t) (by nlinarith [H.hβ1, H.hβ0])
    (by nlinarith [H.hβ1, H.hβ0]) (x - 2 * β * t) (by linarith)
  rw [← hP, ← hI] at h17
  have e17 : (t ^ 2 - (t - 2 * β * t) ^ 2) / 2 = δ := by
    rw [hδ]
    ring
  rw [e17] at h17
  have hA2 : Real.exp (2 * eta + 5 / (d : ℝ)) * Real.exp (2 * eta) ≤ 3 := by
    rw [← Real.exp_add]
    have h1 : Real.exp (2 * eta + 5 / (d : ℝ) + 2 * eta) ≤ Real.exp 1 := Real.exp_le_exp.mpr hA1
    have h2 := Real.exp_one_lt_d9
    linarith
  have hDD : Real.exp (-δ) * Real.exp δ = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [H.Jb_split ht.le hxt hxd]
  exact mid_arith hd0 (H.Lg_Tb_le hx0 hxd) hLg
    (H.Jb_nonneg ht.le (by linarith [H.three_t_lt])) (H.Jb_near ht.le le_rfl)
    (H.rc_integral_nonneg ht.le hxt hxd) hJm (Real.exp_pos _) (Real.exp_pos _)
    (Real.exp_pos _) (Real.exp_pos _) hDD hA2
    (mul_nonneg hP0.le (by linarith)) hI0 h17

/-- Comparison of the tilted tail with the baseline tail beyond the plateau. -/
theorem HQ.Lg_far (H : HQ ϱ d t β C17) {x : ℝ} (hx3 : 3 * t ≤ x) (hxd : x < Real.sqrt d) :
    0 < ∫ s in x..Real.sqrt d, latDensity d s ∧
    Lg (Tb ϱ d t β x) ≤
      Real.exp (4 * β * t ^ 2) * Lg (∫ s in x..Real.sqrt d, latDensity d s) := by
  have ht := H.t_pos
  have hx0 : 0 < x := by linarith
  have hT0 := (baseline_tail H.d_nat (by linarith [H.c0.1]) H.qi hx0 hxd).1
  refine ⟨hT0, ?_⟩
  obtain ⟨T0, hT0def⟩ : ∃ T0 : ℝ, T0 = ∫ s in x..Real.sqrt d, latDensity d s := ⟨_, rfl⟩
  rw [← hT0def] at hT0 ⊢
  have hT01 : T0 ≤ 1 := by
    rw [hT0def, intervalIntegral.integral_of_le hxd.le, ← H.q1]
    exact setIntegral_le_integral H.qi (Filter.Eventually.of_forall H.q_nonneg)
  have hA : 0 ≤ 4 * β * t ^ 2 := by
    have := H.hβ0
    positivity
  have hT : Tb ϱ d t β x ≤ Real.exp (4 * β * t ^ 2) * T0 := by
    rw [hT0def, ← intervalIntegral.integral_const_mul]
    unfold Tb
    refine intervalIntegral.integral_mono_on hxd.le (H.tw_intervalIntegrable _ _)
      ((H.qi.intervalIntegrable).const_mul _) fun s _ => ?_
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (H.h_top s)) (H.q_nonneg s)
  by_cases hV : Real.exp (4 * β * t ^ 2) * T0 ≤ Real.exp 8
  · exact (Lg_mono (H.Tb_pos hx0.le hxd) hT hV).trans (Lg_exp_mul hA hT0)
  · rw [not_le] at hV
    have h1 := H.Lg_Tb_le hx0.le hxd
    have hlog : Real.log T0 ≤ 0 := Real.log_nonpos hT0.le hT01
    have h2 : Real.exp (4 * β * t ^ 2) * T0 * 9 ≤ Real.exp (4 * β * t ^ 2) * Lg T0 := by
      unfold Lg
      have h3 : T0 * 9 ≤ T0 * (9 - Real.log T0) := mul_le_mul_of_nonneg_left (by linarith) hT0.le
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (4 * β * t ^ 2)).le
      linarith [mul_assoc (Real.exp (4 * β * t ^ 2)) T0 9]
    have h5 := nine_le_exp_eight
    nlinarith

/-- The Hardy quantity beyond the plateau. -/
theorem HQ.hardy_far (H : HQ ϱ d t β C17) {x : ℝ} (hx3 : 3 * t ≤ x) (hxd : x < Real.sqrt d) :
    Lg (Tb ϱ d t β x) * Jb ϱ d t β x ≤
      (536 + 162 * C17) / d * (Real.exp (t ^ 2 / 2) / t) := by
  have ht := H.t_pos
  have hd0 := H.d_pos
  have hx0 : 0 < x := by linarith
  have h3d := H.three_t_lt
  obtain ⟨hT0, hLg⟩ := H.Lg_far hx3 hxd
  have hmid := H.hardy_mid (x := 3 * t) (by linarith) le_rfl
  have hbase := baseline H.d_nat H.c0.1 H.c0.2 H.qi (x₀ := 3 * t) (by linarith [H.ht]) hx3 hxd
  obtain ⟨J0, hJ0⟩ : ∃ J0 : ℝ, J0 = ∫ s in (3 * t)..x, 1 / (((d : ℝ) - s ^ 2) * latDensity d s) :=
    ⟨_, rfl⟩
  obtain ⟨T0, hT0def⟩ : ∃ T0 : ℝ, T0 = ∫ s in x..Real.sqrt d, latDensity d s := ⟨_, rfl⟩
  rw [← hJ0, ← hT0def] at hbase
  rw [← hT0def] at hLg hT0
  have hJ00 : 0 ≤ J0 := by
    rw [hJ0]
    exact (baseline_recip H.d_nat (by linarith [H.c0.1]) (by linarith) hx3 hxd).1
  -- the reciprocal weight beyond the plateau
  have hpos : ∀ s ∈ Set.Icc (3 * t) x, 0 < ((d : ℝ) - s ^ 2) * latDensity d s := by
    intro s hs
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have hsd : s < Real.sqrt d := lt_of_le_of_lt hs.2 hxd
    have h1 : s ^ 2 < d := sq_lt_of_lt_sqrt hd0.le hs0 hsd
    exact mul_pos (by linarith) (H.q_pos (H.mem_Ioo hs0 hsd))
  have hqint : IntervalIntegrable
      (fun s : ℝ => 1 / (((d : ℝ) - s ^ 2) * latDensity d s)) volume (3 * t) x := by
    refine ContinuousOn.intervalIntegrable_of_Icc hx3 ?_
    have hsub : Set.Icc (3 * t) x ⊆ Set.Ioo (-Real.sqrt d) (Real.sqrt d) := fun s hs =>
      ⟨by linarith [hs.1, H.sqrt_pos], lt_of_le_of_lt hs.2 hxd⟩
    refine continuousOn_const.div ((by fun_prop : Continuous fun s : ℝ =>
      (d : ℝ) - s ^ 2).continuousOn.mul ((continuousOn_latDensity
        (by have := H.d_nat; omega)).mono hsub)) fun s hs => (hpos s hs).ne'
  have hJm : ∫ s in (3 * t)..x, rc ϱ d t β s ≤ Real.exp (2 * eta - 4 * β * t ^ 2) * J0 := by
    rw [hJ0, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx3
      (H.rc_intervalIntegrable (by linarith) hx3 hxd) (hqint.const_mul _) fun s hs => ?_
    have hp := hpos s hs
    have hfar := H.h_far hs.1
    have e : rc ϱ d t β s = Real.exp (-(β * hinge ϱ t s)) *
        (1 / (((d : ℝ) - s ^ 2) * latDensity d s)) := by
      unfold rc tw
      rw [Real.exp_neg]
      have h1 : Real.exp (β * hinge ϱ t s) ≠ 0 := (Real.exp_pos _).ne'
      have h2 : ((d : ℝ) - s ^ 2) * latDensity d s ≠ 0 := hp.ne'
      have h3 : (d : ℝ) - s ^ 2 ≠ 0 := left_ne_zero_of_mul h2
      have h4 : latDensity d s ≠ 0 := right_ne_zero_of_mul h2
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith))
      (one_div_nonneg.mpr hp.le)
  have hLgT0 : 0 ≤ Lg T0 := by
    have hT01 : T0 ≤ 1 := by
      rw [hT0def, intervalIntegral.integral_of_le hxd.le, ← H.q1]
      exact setIntegral_le_integral H.qi (Filter.Eventually.of_forall H.q_nonneg)
    refine Lg_nonneg hT0 (hT01.trans (Real.one_le_exp (by norm_num)))
  have hLg3 : Lg (Tb ϱ d t β x) ≤ Lg (Tb ϱ d t β (3 * t)) :=
    Lg_mono (H.Tb_pos hx0.le hxd) (H.Tb_anti hx3)
      ((H.Tb_le h3d.le).trans (by linarith [nine_le_exp_eight]))
  have hJ3 : 0 ≤ Jb ϱ d t β (3 * t) := H.Jb_nonneg (by linarith) h3d
  have hJm0 : 0 ≤ ∫ s in (3 * t)..x, rc ϱ d t β s := H.rc_integral_nonneg (by linarith) hx3 hxd
  have h1 : Lg (Tb ϱ d t β x) * Jb ϱ d t β (3 * t) ≤
      (336 + 162 * C17) / d * (Real.exp (t ^ 2 / 2) / t) :=
    (mul_le_mul_of_nonneg_right hLg3 hJ3).trans hmid
  have h2 : Lg (Tb ϱ d t β x) * (∫ s in (3 * t)..x, rc ϱ d t β s) ≤
      Real.exp (4 * β * t ^ 2) * Lg T0 * (Real.exp (2 * eta - 4 * β * t ^ 2) * J0) :=
    mul_le_mul hLg hJm hJm0 (mul_nonneg (Real.exp_pos _).le hLgT0)
  have e2 : Real.exp (4 * β * t ^ 2) * Lg T0 * (Real.exp (2 * eta - 4 * β * t ^ 2) * J0) =
      Real.exp (2 * eta) * (Lg T0 * J0) := by
    have e3 : Real.exp (4 * β * t ^ 2) * Real.exp (2 * eta - 4 * β * t ^ 2) =
        Real.exp (2 * eta) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (4 * β * t ^ 2) * Lg T0 * (Real.exp (2 * eta - 4 * β * t ^ 2) * J0)
        = (Real.exp (4 * β * t ^ 2) * Real.exp (2 * eta - 4 * β * t ^ 2)) * (Lg T0 * J0) := by
          ring
      _ = Real.exp (2 * eta) * (Lg T0 * J0) := by rw [e3]
  have h2η : Real.exp (2 * eta) ≤ 2 := by
    have h1 : Real.exp (2 * eta) ≤ Real.exp (1 / 2) :=
      Real.exp_le_exp.mpr (by unfold eta; norm_num)
    have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have h3 := Real.exp_one_lt_d9
    nlinarith [sq_nonneg (Real.exp (1 / 2) - 2)]
  have hE1 := one_le_exp_div H
  have h3 : Real.exp (2 * eta) * (Lg T0 * J0) ≤ 200 / d * (Real.exp (t ^ 2 / 2) / t) := by
    have hLJ0 : 0 ≤ Lg T0 * J0 := mul_nonneg hLgT0 hJ00
    calc Real.exp (2 * eta) * (Lg T0 * J0) ≤ 2 * (100 / d) :=
          mul_le_mul h2η hbase hLJ0 (by norm_num)
      _ = 200 / d * 1 := by ring
      _ ≤ 200 / d * (Real.exp (t ^ 2 / 2) / t) :=
          mul_le_mul_of_nonneg_left hE1 (by positivity)
  rw [H.Jb_split (by linarith) hx3 hxd, mul_add]
  calc Lg (Tb ϱ d t β x) * Jb ϱ d t β (3 * t) +
        Lg (Tb ϱ d t β x) * (∫ s in (3 * t)..x, rc ϱ d t β s)
      ≤ (336 + 162 * C17) / d * (Real.exp (t ^ 2 / 2) / t) +
        200 / d * (Real.exp (t ^ 2 / 2) / t) := by
        rw [e2] at h2
        linarith
    _ = (536 + 162 * C17) / d * (Real.exp (t ^ 2 / 2) / t) := by ring

/-- The Hardy quantity of the tilted latitude density, on the whole range. -/
theorem HQ.hardy_all (H : HQ ϱ d t β C17) {x : ℝ} (hx0 : 0 < x) (hxd : x < Real.sqrt d) :
    Lg (Tb ϱ d t β x) * Jb ϱ d t β x ≤
      (536 + 162 * C17) / d * (Real.exp (t ^ 2 / 2) / t) := by
  have ht := H.t_pos
  have hd0 := H.d_pos
  have hE1 := one_le_exp_div H
  have hE0 : 0 ≤ Real.exp (t ^ 2 / 2) / t := by positivity
  have hC := H.hC17
  have hmono : (336 + 162 * C17) / d * (Real.exp (t ^ 2 / 2) / t) ≤
      (536 + 162 * C17) / d * (Real.exp (t ^ 2 / 2) / t) := by
    refine mul_le_mul_of_nonneg_right ?_ hE0
    exact div_le_div_of_nonneg_right (by linarith) hd0.le
  rcases le_total x t with hxt | hxt
  · have h1 := H.Lg_Tb_le hx0.le hxd
    have h2 := H.Jb_near hx0.le hxt
    have h3 := H.Jb_nonneg hx0.le hxd
    have h4 : Lg (Tb ϱ d t β x) * Jb ϱ d t β x ≤ 28 * (12 / d * (Real.exp (t ^ 2 / 2) / t)) :=
      mul_le_mul h1 h2 h3 (by norm_num)
    have h5 : 28 * (12 / (d : ℝ) * (Real.exp (t ^ 2 / 2) / t)) ≤
        (336 + 162 * C17) / d * (Real.exp (t ^ 2 / 2) / t) := by
      have e : 28 * (12 / (d : ℝ) * (Real.exp (t ^ 2 / 2) / t)) =
          336 / d * (Real.exp (t ^ 2 / 2) / t) := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ hE0
      exact div_le_div_of_nonneg_right (by linarith) hd0.le
    linarith
  · rcases le_total x (3 * t) with hx3 | hx3
    · exact (H.hardy_mid hxt hx3).trans hmono
    · exact H.hardy_far hx3 hxd

/-- The normalized tilted density of the latitude. -/
noncomputable def rhoB (ϱ : ℝ → ℝ) (d : ℕ) (t β s : ℝ) : ℝ := tw ϱ d t β s / angZ ϱ d t β

/-- The Hardy condition of the one-dimensional criterion for the tilted latitude law. -/
theorem HQ.hBx (H : HQ ϱ d t β C17) (hZ1 : 1 ≤ angZ ϱ d t β) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 (Real.sqrt d)) :
    (∫ s in x..Real.sqrt d, rhoB ϱ d t β s) *
        Real.log ((1 + Real.exp 5) / ∫ s in x..Real.sqrt d, rhoB ϱ d t β s) *
        (∫ s in (0 : ℝ)..x, 1 / (((d : ℝ) - s ^ 2) * rhoB ϱ d t β s)) ≤
      (536 + 162 * C17) / d * (Real.exp (t ^ 2 / 2) / t) := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = angZ ϱ d t β := ⟨_, rfl⟩
  have hZ0 : 0 < Z := by
    rw [hZdef]
    linarith
  have hZ31 : Z ≤ 3.1 := by
    rw [hZdef]
    exact H.hZ
  have hT : ∫ s in x..Real.sqrt d, rhoB ϱ d t β s = Tb ϱ d t β x / Z := by
    unfold rhoB Tb
    rw [← hZdef, intervalIntegral.integral_div]
  have hJ : ∫ s in (0 : ℝ)..x, 1 / (((d : ℝ) - s ^ 2) * rhoB ϱ d t β s) = Z * Jb ϱ d t β x := by
    unfold Jb
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    show 1 / (((d : ℝ) - s ^ 2) * rhoB ϱ d t β s) = Z * rc ϱ d t β s
    unfold rhoB rc
    rw [← hZdef, ← mul_div_assoc, one_div_div, mul_one_div]
  rw [hT, hJ]
  have hTpos := H.Tb_pos hx.1.le hx.2
  have hJ0 := H.Jb_nonneg hx.1.le hx.2
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = Tb ϱ d t β x := ⟨_, rfl⟩
  obtain ⟨J, hJdef⟩ : ∃ J : ℝ, J = Jb ϱ d t β x := ⟨_, rfl⟩
  have hall := H.hardy_all hx.1 hx.2
  rw [← hTdef, ← hJdef] at hall ⊢
  rw [← hTdef] at hTpos
  rw [← hJdef] at hJ0
  have hlog : Real.log ((1 + Real.exp 5) / (T / Z)) ≤ 9 - Real.log T := by
    have h1 : (0 : ℝ) < 1 + Real.exp 5 := by positivity
    rw [Real.log_div h1.ne' (div_pos hTpos hZ0).ne', Real.log_div hTpos.ne' hZ0.ne']
    have h2 : Real.log (1 + Real.exp 5) ≤ 6 := by
      rw [Real.log_le_iff_le_exp h1]
      have h3 : Real.exp 6 = Real.exp 5 * Real.exp 1 := by
        rw [← Real.exp_add]
        norm_num
      have h4 := Real.add_one_le_exp (1 : ℝ)
      have h5 : (1 : ℝ) ≤ Real.exp 5 := Real.one_le_exp (by norm_num)
      rw [h3]
      nlinarith
    have h3 : Real.log Z ≤ 3 := by
      have := Real.log_le_sub_one_of_pos hZ0
      linarith
    linarith
  have e : T / Z * Real.log ((1 + Real.exp 5) / (T / Z)) * (Z * J) =
      T * Real.log ((1 + Real.exp 5) / (T / Z)) * J := by
    field_simp
  rw [e]
  have h1 : T * Real.log ((1 + Real.exp 5) / (T / Z)) * J ≤ Lg T * J := by
    unfold Lg
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hTpos.le) hJ0
  exact h1.trans hall

end HardyQuantity

/-! ### Latitude coordinates on the sphere -/

section Latitude

/-- The cosine of the latitude, `s / √d` clipped to `[-1, 1]`. -/
noncomputable def cc (d : ℕ) (s : ℝ) : ℝ := max (-1) (min 1 (s / Real.sqrt d))

/-- The sine of the latitude. -/
noncomputable def ss (d : ℕ) (s : ℝ) : ℝ := Real.sqrt (1 - cc d s ^ 2)

theorem continuous_cc (d : ℕ) : Continuous (cc d) :=
  continuous_const.max (continuous_const.min (continuous_id.div_const _))

theorem cc_mem (d : ℕ) (s : ℝ) : -1 ≤ cc d s ∧ cc d s ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem cc_sq_le (d : ℕ) (s : ℝ) : cc d s ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ := cc_mem d s
  nlinarith

theorem continuous_ss (d : ℕ) : Continuous (ss d) :=
  Real.continuous_sqrt.comp (continuous_const.sub ((continuous_cc d).pow 2))

theorem cc_sq_add_ss_sq (d : ℕ) (s : ℝ) : cc d s ^ 2 + ss d s ^ 2 = 1 := by
  unfold ss
  rw [Real.sq_sqrt (by linarith [cc_sq_le d s])]
  ring

theorem ss_sq_le (d : ℕ) (s : ℝ) : ss d s ^ 2 ≤ 1 := by
  nlinarith [cc_sq_add_ss_sq d s, sq_nonneg (cc d s)]

theorem cc_of_abs_le {d : ℕ} (hd : 0 < (d : ℝ)) {s : ℝ} (hs : |s| ≤ Real.sqrt d) :
    cc d s = s / Real.sqrt d := by
  have hr : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  obtain ⟨h1, h2⟩ := abs_le.mp hs
  unfold cc
  rw [min_eq_right ((div_le_one hr).mpr h2), max_eq_right]
  rw [le_div_iff₀ hr]
  linarith

theorem ss_pos {d : ℕ} (hd : 0 < (d : ℝ)) {s : ℝ} (hs : |s| < Real.sqrt d) : 0 < ss d s := by
  unfold ss
  rw [Real.sqrt_pos, cc_of_abs_le hd hs.le, div_pow, Real.sq_sqrt hd.le, sub_pos, div_lt_one hd]
  exact sq_lt_of_abs_lt_sqrt hd.le hs

/-- `d · sin² = d - s²` inside the range. -/
theorem ss_sq_mul {d : ℕ} (hd : 0 < (d : ℝ)) {s : ℝ} (hs : |s| ≤ Real.sqrt d) :
    (d : ℝ) * ss d s ^ 2 = d - s ^ 2 := by
  have h := cc_sq_add_ss_sq d s
  rw [cc_of_abs_le hd hs, div_pow, Real.sq_sqrt hd.le] at h
  have h2 : ss d s ^ 2 = 1 - s ^ 2 / d := by linarith
  rw [h2]
  field_simp

end Latitude

/-! ### An orthonormal frame adapted to the hidden direction -/

section Frame

variable {m : ℕ}

/-- The inclusion of `ℝ^m` as the last `m` coordinates of `ℝ^{m+1}`. -/
noncomputable def incl (m : ℕ) : Point m →ₗᵢ[ℝ] Point (m + 1) where
  toFun w := WithLp.toLp 2 (Fin.cons (0 : ℝ) (fun i : Fin m => w i) : Fin (m + 1) → ℝ)
  map_add' w w' := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  map_smul' c w := by
    ext j
    refine Fin.cases ?_ (fun i => ?_) j <;> simp
  norm_map' w := by
    show ‖WithLp.toLp 2 (Fin.cons (0 : ℝ) (fun i : Fin m => w i) : Fin (m + 1) → ℝ)‖ = ‖w‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_succ]
    simp

theorem incl_apply (w : Point m) :
    incl m w = WithLp.toLp 2 (Fin.cons (0 : ℝ) (fun i : Fin m => w i) : Fin (m + 1) → ℝ) := rfl

/-- An isometric copy of `ℝ^m` orthogonal to `u`, with the Lebesgue measure splitting as a
product. -/
theorem exists_frame (m : ℕ) (u : Point (m + 1)) (hu : ‖u‖ = 1) :
    ∃ ι : Point m →ₗᵢ[ℝ] Point (m + 1), (∀ w, ⟪u, ι w⟫ = 0) ∧
      MeasurePreserving (fun p : ℝ × Point m => p.1 • u + ι p.2) (volume.prod volume) volume := by
  classical
  have hv : Orthonormal ℝ (({0} : Set (Fin (m + 1))).domRestrict (fun _ => u)) := by
    refine ⟨fun i => hu, fun i j hij => ?_⟩
    exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (ι := Fin (m + 1)) (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (m + 1))) (by simp) hv
  have hb0 : b 0 = u := hb 0 (Set.mem_singleton 0)
  have h₀ : MeasurePreserving (Prod.map id (WithLp.ofLp : Point m → Fin m → ℝ))
      ((volume : Measure ℝ).prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin m))
  have h₁ : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
      (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  have h₂ : MeasurePreserving
      (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → EuclideanSpace ℝ (Fin (m + 1))) volume volume :=
    PiLp.volume_preserving_toLp (Fin (m + 1))
  have h₃ : MeasurePreserving b.repr.symm volume volume := b.measurePreserving_repr_symm
  refine ⟨b.repr.symm.toLinearIsometry.comp (incl m), fun w => ?_, ?_⟩
  · show ⟪u, b.repr.symm (incl m w)⟫ = 0
    rw [← hb0, ← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply, incl_apply]
    simp
  · have hfun : (fun p : ℝ × Point m =>
        p.1 • u + (b.repr.symm.toLinearIsometry.comp (incl m)) p.2) =
        fun p => b.repr.symm (WithLp.toLp 2
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
            (Prod.map id (WithLp.ofLp : Point m → Fin m → ℝ) p))) := by
      funext p
      have e1 : p.1 • b 0 + b.repr.symm (incl m p.2) =
          b.repr.symm (p.1 • EuclideanSpace.single 0 1 + incl m p.2) := by
        rw [map_add, map_smul, b.repr_symm_single]
      show p.1 • u + b.repr.symm (incl m p.2) = _
      rw [← hb0, e1]
      congr 1
      ext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [incl_apply]
    rw [hfun]
    exact h₃.comp (h₂.comp (h₁.comp h₀))

variable {u : Point (m + 1)} {ι : Point m →ₗᵢ[ℝ] Point (m + 1)}

theorem inner_frame (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0) (a : ℝ) (w : Point m) :
    ⟪u, a • u + ι w⟫ = a := by
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, hι]
  ring

theorem norm_frame_sq (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0) (a : ℝ) (w : Point m) :
    ‖a • u + ι w‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, hι, norm_smul, mul_pow, hu, ι.norm_map,
    Real.norm_eq_abs, sq_abs]
  ring

theorem gamma0_const_ne_zero (d : ℕ) : ((partition (baseB d))⁻¹).toReal ≠ 0 := by
  have := gamma0_isProbabilityMeasure d
  have h := integral_gamma0 (d := d) (fun _ : Point d => (1 : ℝ))
  rw [integral_const, probReal_univ, one_smul] at h
  intro h0
  rw [h0, zero_smul] at h
  exact one_ne_zero h

/-- Slicing the Gaussian measure along the hidden direction. -/
theorem slice_formula (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0)
    (hmp : MeasurePreserving (fun p : ℝ × Point m => p.1 • u + ι p.2) (volume.prod volume) volume)
    {F : Point (m + 1) → ℝ} (hF : BM F) :
    ∫ x, F x ∂(gamma0 (m + 1)) = ((partition (baseB (m + 1)))⁻¹).toReal *
      ∫ a : ℝ, Real.exp (-(3 / 4 : ℝ) * a ^ 2) *
        ((((partition (baseB m))⁻¹).toReal)⁻¹ * ∫ w, F (a • u + ι w) ∂(gamma0 m)) := by
  obtain ⟨G, hGdef⟩ : ∃ G : Point (m + 1) → ℝ,
      G = fun x => Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) * F x := ⟨_, rfl⟩
  have hw : Integrable (fun x : Point (m + 1) => Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2)) :=
    integrable_exp_neg_sq (m + 1) (by norm_num)
  have hint : Integrable G := by
    rw [hGdef]
    exact (hF.mul_integrable hw).congr (ae_of_all _ fun x => mul_comm _ _)
  have hGm : Measurable G := by
    rw [hGdef]
    exact (by fun_prop : Measurable fun x : Point (m + 1) =>
      Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2)).mul hF.meas
  have h1 : ∫ x : Point (m + 1), G x =
      ∫ p : ℝ × Point m, G (p.1 • u + ι p.2) ∂((volume : Measure ℝ).prod volume) := by
    have h := integral_map (μ := (volume : Measure ℝ).prod (volume : Measure (Point m)))
      hmp.measurable.aemeasurable (f := G) hGm.aestronglyMeasurable
    rw [hmp.map_eq] at h
    exact h
  have hint2 : Integrable (fun p : ℝ × Point m => G (p.1 • u + ι p.2))
      ((volume : Measure ℝ).prod volume) :=
    (hmp.integrable_comp hGm.aestronglyMeasurable).mpr hint
  have h0 : ∫ x, F x ∂(gamma0 (m + 1)) =
      ((partition (baseB (m + 1)))⁻¹).toReal * ∫ x : Point (m + 1), G x := by
    rw [integral_gamma0, smul_eq_mul, hGdef]
    rfl
  rw [h0, h1, integral_prod _ hint2]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  show ∫ w : Point m, G (a • u + ι w) = Real.exp (-(3 / 4 : ℝ) * a ^ 2) *
    ((((partition (baseB m))⁻¹).toReal)⁻¹ * ∫ w, F (a • u + ι w) ∂(gamma0 m))
  rw [integral_gamma0 (fun w : Point m => F (a • u + ι w)), smul_eq_mul,
    ← mul_assoc (((partition (baseB m))⁻¹).toReal)⁻¹, inv_mul_cancel₀ (gamma0_const_ne_zero m),
    one_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  show G (a • u + ι w) = Real.exp (-(3 / 4 : ℝ) * a ^ 2) *
    (Real.exp (-(3 / 4 : ℝ) * ‖w‖ ^ 2) • F (a • u + ι w))
  rw [hGdef, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
  show Real.exp (-(3 / 4 : ℝ) * ‖a • u + ι w‖ ^ 2) * F (a • u + ι w) = _
  rw [norm_frame_sq hu hι]
  congr 2
  ring

theorem slice_congr (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0)
    (hmp : MeasurePreserving (fun p : ℝ × Point m => p.1 • u + ι p.2) (volume.prod volume) volume)
    {F G : Point (m + 1) → ℝ} (hF : BM F) (hG : BM G)
    (h : ∀ a : ℝ, ∫ w, F (a • u + ι w) ∂(gamma0 m) = ∫ w, G (a • u + ι w) ∂(gamma0 m)) :
    ∫ x, F x ∂(gamma0 (m + 1)) = ∫ x, G x ∂(gamma0 (m + 1)) := by
  rw [slice_formula hu hι hmp hF, slice_formula hu hι hmp hG]
  simp_rw [h]

/-- The point of the unit sphere with latitude `s` and fiber coordinate `η`. -/
noncomputable def hat (u : Point (m + 1)) (ι : Point m →ₗᵢ[ℝ] Point (m + 1)) (s : ℝ)
    (η : Point m) : Point (m + 1) := cc (m + 1) s • u + ss (m + 1) s • ι η

theorem hat_eq (s : ℝ) (η : Point m) :
    hat u ι s η = cc (m + 1) s • u + ι (ss (m + 1) s • η) := by
  unfold hat
  rw [map_smul]

theorem norm_hat (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0) (s : ℝ) {η : Point m}
    (hη : ‖η‖ = 1) : ‖hat u ι s η‖ = 1 := by
  have h := norm_frame_sq hu hι (cc (m + 1) s) (ss (m + 1) s • η)
  rw [← hat_eq, norm_smul, hη, mul_one, Real.norm_eq_abs, sq_abs, cc_sq_add_ss_sq] at h
  calc ‖hat u ι s η‖ = Real.sqrt (‖hat u ι s η‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = 1 := by rw [h, Real.sqrt_one]

theorem inner_hat (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0) (s : ℝ) (η : Point m) :
    ⟪u, hat u ι s η⟫ = cc (m + 1) s := by
  rw [hat_eq, inner_frame hu hι]

theorem continuous_hat :
    Continuous (fun p : ℝ × Sph m => hat u ι p.1 (p.2 : Point m)) :=
  (((continuous_cc _).comp continuous_fst).smul continuous_const).add
    (((continuous_ss _).comp continuous_fst).smul
      (ι.continuous.comp (continuous_subtype_val.comp continuous_snd)))

theorem nu_hat (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0) (s : ℝ) (η : Sph m) :
    nu (hat u ι s (η : Point m)) = hat u ι s (η : Point m) := by
  unfold nu
  rw [norm_hat hu hι s (norm_eq_of_mem_sphere η), inv_one, one_smul]

/-- The direction of a point in terms of its latitude and of the direction of its
component orthogonal to `u`. -/
theorem nu_frame (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0) (a : ℝ) {r : ℝ} (hr : 0 < r)
    {η : Point m} (hη : ‖η‖ = 1) {w : Point m} (hw : ‖w‖ = r) :
    nu (a • u + ι (r • η)) = hat u ι (lat (m + 1) u (a • u + ι w)) η := by
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = Real.sqrt (a ^ 2 + r ^ 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by
    rw [hρdef]
    exact Real.sqrt_pos.mpr (by positivity)
  have hρ2 : ρ ^ 2 = a ^ 2 + r ^ 2 := by
    rw [hρdef, Real.sq_sqrt (by positivity)]
  have hn1 : ‖a • u + ι (r • η)‖ = ρ := by
    have h := norm_frame_sq hu hι a (r • η)
    rw [norm_smul, hη, mul_one, Real.norm_eq_abs, sq_abs] at h
    rw [hρdef, ← h, Real.sqrt_sq (norm_nonneg _)]
  have hn2 : ‖a • u + ι w‖ = ρ := by
    have h := norm_frame_sq hu hι a w
    rw [hw] at h
    rw [hρdef, ← h, Real.sqrt_sq (norm_nonneg _)]
  have hd0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hsd : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hd0
  have hlat : lat (m + 1) u (a • u + ι w) = Real.sqrt ((m + 1 : ℕ) : ℝ) * (a / ρ) := by
    rw [lat_eq, inner_frame hu hι, hn2]
  have ha : |a| ≤ ρ := by
    rw [hρdef]
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg r])
  have habs : |a / ρ| ≤ 1 := by
    rw [abs_div, abs_of_pos hρ0, div_le_one hρ0]
    exact ha
  have hcc : cc (m + 1) (lat (m + 1) u (a • u + ι w)) = a / ρ := by
    rw [hlat, cc_of_abs_le hd0, mul_div_cancel_left₀ _ hsd.ne']
    rw [abs_mul, abs_of_pos hsd]
    exact mul_le_of_le_one_right hsd.le habs
  have hss : ss (m + 1) (lat (m + 1) u (a • u + ι w)) = r / ρ := by
    unfold ss
    rw [hcc]
    have e : 1 - (a / ρ) ^ 2 = (r / ρ) ^ 2 := by
      field_simp
      linarith
    rw [e, Real.sqrt_sq (div_nonneg hr.le hρ0.le)]
  unfold nu hat
  rw [hn1, hcc, hss, map_smul, smul_add, smul_smul, smul_smul, inv_mul_eq_div, inv_mul_eq_div]

/-- The uniform measure on the sphere in latitude–fiber coordinates. -/
theorem sphere_product (hm : 1 ≤ m) (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0)
    (hmp : MeasurePreserving (fun p : ℝ × Point m => p.1 • u + ι p.2) (volume.prod volume) volume)
    (hmap : (gamma0 (m + 1)).map (lat (m + 1) u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity (m + 1) s)))
    {k : Point (m + 1) → ℝ} (hk : BM (fun x : Point (m + 1) => k (nu x))) :
    ∫ θ : Sph (m + 1), k θ ∂(sphereUnif (m + 1)) =
      ∫ s, (∫ η : Sph m, k (hat u ι s η) ∂(sphereUnif m)) * latDensity (m + 1) s := by
  have := sphereUnif_isProbabilityMeasure hm
  have hP : BM (fun p : ℝ × Sph m => k (hat u ι p.1 (p.2 : Point m))) := by
    have e : (fun p : ℝ × Sph m => k (hat u ι p.1 (p.2 : Point m))) =
        fun p : ℝ × Sph m => k (nu (hat u ι p.1 (p.2 : Point m))) := by
      funext p
      rw [nu_hat hu hι]
    rw [e]
    exact hk.comp_measurable (continuous_hat (u := u) (ι := ι)).measurable
  have hΨ : BM (fun s : ℝ => ∫ η : Sph m, k (hat u ι s η) ∂(sphereUnif m)) := hP.integral_right
  rw [← integral_gamma0_comp_nu (Nat.le_add_left 1 m) hk,
    ← integral_comp_lat hmap (latDensity_nonneg (by omega)) hΨ.meas]
  refine slice_congr hu hι hmp hk (hΨ.comp_measurable (measurable_lat (m + 1) u)) fun a => ?_
  show ∫ w, k (nu (a • u + ι w)) ∂(gamma0 m) =
    ∫ w, (∫ η : Sph m, k (hat u ι (lat (m + 1) u (a • u + ι w)) η) ∂(sphereUnif m)) ∂(gamma0 m)
  have hH : BM (fun w : Point m => k (nu (a • u + ι w))) :=
    hk.comp_measurable (measurable_const.add ι.continuous.measurable)
  rw [integral_gamma0_polar hm hH]
  refine integral_congr_ae ?_
  filter_upwards [gamma0_ae_ne_zero hm] with w hw
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  unfold sphMean
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  show k (nu (a • u + ι (‖w‖ • (θ : Point m)))) =
    k (hat u ι (lat (m + 1) u (a • u + ι w)) θ)
  rw [nu_frame hu hι a hr (norm_eq_of_mem_sphere θ) rfl]

end Frame

/-! ### The tilted law of the latitude -/

section TiltedLaw

variable {ϱ : ℝ → ℝ} {d : ℕ} {t β C17 : ℝ}

/-- The law of the latitude under the tilted angular law. -/
noncomputable def muB (ϱ : ℝ → ℝ) (d : ℕ) (t β : ℝ) : Measure ℝ :=
  volume.withDensity (fun s => ENNReal.ofReal (rhoB ϱ d t β s))

theorem HQ.rhoB_meas (H : HQ ϱ d t β C17) : Measurable (rhoB ϱ d t β) :=
  (H.BM_exp.meas.mul (measurable_latDensity d)).div_const _

theorem HQ.rhoB_nonneg (H : HQ ϱ d t β C17) (hZ1 : 1 ≤ angZ ϱ d t β) (s : ℝ) :
    0 ≤ rhoB ϱ d t β s :=
  div_nonneg (H.tw_nonneg s) (by linarith)

theorem HQ.rhoB_integrable (H : HQ ϱ d t β C17) : Integrable (rhoB ϱ d t β) :=
  H.integrable_tw.div_const _

theorem HQ.rhoB_integral (H : HQ ϱ d t β C17) (hZ1 : 1 ≤ angZ ϱ d t β) :
    ∫ s, rhoB ϱ d t β s = 1 := by
  unfold rhoB
  rw [integral_div, H.integral_tw, div_self (by linarith)]

theorem HQ.rhoB_pos (H : HQ ϱ d t β C17) (hZ1 : 1 ≤ angZ ϱ d t β) {s : ℝ}
    (hs : s ∈ Set.Ioo (-Real.sqrt d) (Real.sqrt d)) : 0 < rhoB ϱ d t β s :=
  div_pos (H.tw_pos (abs_lt.mpr hs)) (by linarith)

theorem HQ.rhoB_out (_H : HQ ϱ d t β C17) {s : ℝ}
    (hs : s ∉ Set.Ioo (-Real.sqrt d) (Real.sqrt d)) : rhoB ϱ d t β s = 0 := by
  have h : Real.sqrt d ≤ |s| := by
    by_contra hcon
    exact hs (abs_lt.mp (not_le.mp hcon))
  unfold rhoB tw
  rw [latDensity_eq_zero h, mul_zero, zero_div]

theorem HQ.rhoB_even (H : HQ ϱ d t β C17) (s : ℝ) : rhoB ϱ d t β (-s) = rhoB ϱ d t β s := by
  unfold rhoB tw
  rw [H.even, latDensity_even]

theorem HQ.rhoB_contOn (H : HQ ϱ d t β C17) :
    ContinuousOn (rhoB ϱ d t β) (Set.Ioo (-Real.sqrt d) (Real.sqrt d)) :=
  H.continuousOn_tw.div_const _

theorem HQ.muB_prob (H : HQ ϱ d t β C17) (hZ1 : 1 ≤ angZ ϱ d t β) :
    IsProbabilityMeasure (muB ϱ d t β) := by
  constructor
  unfold muB
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal H.rhoB_integrable (ae_of_all _ (H.rhoB_nonneg hZ1)),
    H.rhoB_integral hZ1, ENNReal.ofReal_one]

theorem HQ.integral_muB (H : HQ ϱ d t β C17) (hZ1 : 1 ≤ angZ ϱ d t β) (F : ℝ → ℝ) :
    ∫ s, F s ∂(muB ϱ d t β) = ∫ s, F s * rhoB ϱ d t β s :=
  integral_withDensity_ofReal H.rhoB_meas (H.rhoB_nonneg hZ1) F

theorem HQ.hingeOK (H : HQ ϱ d t β C17) : HingeOK ϱ t := ⟨H.cont, H.range⟩

end TiltedLaw

/-! ### Derivatives along meridians -/

section Slices

theorem hasDerivAt_cc {d : ℕ} (hd : 0 < (d : ℝ)) {s : ℝ} (hs : |s| < Real.sqrt d) :
    HasDerivAt (cc d) (1 / Real.sqrt d) s := by
  have h1 : HasDerivAt (fun s' : ℝ => s' / Real.sqrt d) (1 / Real.sqrt d) s :=
    (hasDerivAt_id s).div_const _
  refine h1.congr_of_eventuallyEq ?_
  have hopen : IsOpen {s' : ℝ | |s'| < Real.sqrt d} := isOpen_lt continuous_abs continuous_const
  filter_upwards [hopen.mem_nhds hs] with s' hs'
  exact cc_of_abs_le hd (le_of_lt hs')

theorem hasDerivAt_ss {d : ℕ} (hd : 0 < (d : ℝ)) {s : ℝ} (hs : |s| < Real.sqrt d) :
    HasDerivAt (ss d) (-(cc d s / (Real.sqrt d * ss d s))) s := by
  have hc := hasDerivAt_cc hd hs
  have h1 : HasDerivAt (fun s' => 1 - cc d s' ^ 2) (-(2 * cc d s * (1 / Real.sqrt d))) s := by
    refine ((hc.pow 2).const_sub 1).congr_deriv ?_
    norm_num
  have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hss : ss d s ≠ 0 := (ss_pos hd hs).ne'
  have hne : 1 - cc d s ^ 2 ≠ 0 := by
    have h := ss_pos hd hs
    unfold ss at h
    exact (Real.sqrt_pos.mp h).ne'
  have h2 : HasDerivAt (ss d)
      (-(2 * cc d s * (1 / Real.sqrt d)) / (2 * Real.sqrt (1 - cc d s ^ 2))) s := h1.sqrt hne
  refine h2.congr_deriv ?_
  show -(2 * cc d s * (1 / Real.sqrt d)) / (2 * ss d s) = -(cc d s / (Real.sqrt d * ss d s))
  field_simp

theorem hasDerivAt_path {n d : ℕ} (hd : 0 < (d : ℝ)) (u e : Point n) {s : ℝ}
    (hs : |s| < Real.sqrt d) :
    HasDerivAt (fun s' : ℝ => cc d s' • u + ss d s' • e)
      ((1 / (Real.sqrt d * ss d s)) • (ss d s • u - cc d s • e)) s := by
  have h := ((hasDerivAt_cc hd hs).smul_const u).add ((hasDerivAt_ss hd hs).smul_const e)
  refine h.congr_deriv ?_
  have hsd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hss : ss d s ≠ 0 := (ss_pos hd hs).ne'
  rw [smul_sub, smul_smul, smul_smul, neg_smul, ← sub_eq_add_neg]
  congr 2
  · field_simp
  · field_simp

/-- The derivative of a function along a meridian. -/
theorem hasDerivAt_slice {n d : ℕ} (hd : 0 < (d : ℝ)) {f : Point n → ℝ} (hf : ContDiff ℝ 1 f)
    (u e : Point n) {s : ℝ} (hs : |s| < Real.sqrt d) :
    HasDerivAt (fun s' : ℝ => f (cc d s' • u + ss d s' • e))
      (1 / (Real.sqrt d * ss d s) *
        ⟪gradient f (cc d s • u + ss d s • e), ss d s • u - cc d s • e⟫) s := by
  have hdf : HasFDerivAt f (fderiv ℝ f (cc d s • u + ss d s • e)) (cc d s • u + ss d s • e) :=
    ((hf.differentiable one_ne_zero) _).hasFDerivAt
  have h := hdf.comp_hasDerivAt s (hasDerivAt_path hd u e hs)
  refine h.congr_deriv ?_
  rw [fderiv_eq_inner_gradient, real_inner_smul_right]

theorem slice_energy {d : ℕ} (hd : 0 < (d : ℝ)) {s : ℝ} (hs : |s| < Real.sqrt d) (W ρ : ℝ) :
    W ^ 2 * ρ = (1 / (Real.sqrt d * ss d s) * W) ^ 2 * (((d : ℝ) - s ^ 2) * ρ) := by
  have hss : ss d s ≠ 0 := (ss_pos hd hs).ne'
  have h1 := ss_sq_mul hd hs.le
  have h2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have h3 : (1 / (Real.sqrt d * ss d s) * W) ^ 2 = W ^ 2 / ((d : ℝ) * ss d s ^ 2) := by
    rw [one_div_mul_eq_div, div_pow, mul_pow, h2]
  rw [h3, ← h1]
  have hd' : (d : ℝ) ≠ 0 := hd.ne'
  field_simp

end Slices

/-! ### Fibers of the latitude -/

section Fibers

variable {m : ℕ} {u : Point (m + 1)} {ι : Point m →ₗᵢ[ℝ] Point (m + 1)}

/-- The unit tangent vector of the meridian through `hat u ι s η`. -/
noncomputable def mer (u : Point (m + 1)) (ι : Point m →ₗᵢ[ℝ] Point (m + 1)) (s : ℝ)
    (η : Point m) : Point (m + 1) := ss (m + 1) s • u - cc (m + 1) s • ι η

theorem continuous_mer : Continuous (fun p : ℝ × Sph m => mer u ι p.1 (p.2 : Point m)) :=
  (((continuous_ss _).comp continuous_fst).smul continuous_const).sub
    (((continuous_cc _).comp continuous_fst).smul
      (ι.continuous.comp (continuous_subtype_val.comp continuous_snd)))

theorem BM_hat {g : Point (m + 1) → ℝ} (hg : Continuous g) (hu : ‖u‖ = 1)
    (hι : ∀ w, ⟪u, ι w⟫ = 0) :
    BM (fun p : ℝ × Sph m => g (hat u ι p.1 (p.2 : Point m))) := by
  obtain ⟨C, -, hC⟩ := exists_bound_unitBall hg
  exact ⟨(hg.comp continuous_hat).measurable, C,
    fun p => hC _ (norm_hat hu hι p.1 (norm_eq_of_mem_sphere p.2)).le⟩

theorem BM_nu_hat {g : Point (m + 1) → ℝ} (hg : BM (fun x : Point (m + 1) => g (nu x)))
    (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0) :
    BM (fun p : ℝ × Sph m => g (hat u ι p.1 (p.2 : Point m))) := by
  have e : (fun p : ℝ × Sph m => g (hat u ι p.1 (p.2 : Point m))) =
      fun p : ℝ × Sph m => g (nu (hat u ι p.1 (p.2 : Point m))) := by
    funext p
    rw [nu_hat hu hι]
  rw [e]
  exact hg.comp_measurable (continuous_hat (u := u) (ι := ι)).measurable

/-- The gradient of the restriction of `f` to a fiber of the latitude. -/
theorem inner_gradient_fib {f : Point (m + 1) → ℝ} (hf : ContDiff ℝ 1 f) (s : ℝ)
    (y z : Point m) :
    ⟪gradient (fun y' : Point m => f (hat u ι s y')) y, z⟫ =
      ss (m + 1) s * ⟪gradient f (hat u ι s y), ι z⟫ := by
  have hdf : HasFDerivAt f (fderiv ℝ f (hat u ι s y)) (hat u ι s y) :=
    ((hf.differentiable one_ne_zero) _).hasFDerivAt
  have hpath : HasFDerivAt (fun y' : Point m => hat u ι s y')
      (ss (m + 1) s • ι.toContinuousLinearMap) y := by
    unfold hat
    exact (ι.toContinuousLinearMap.hasFDerivAt.const_smul (ss (m + 1) s)).const_add
      (cc (m + 1) s • u)
  have h : fderiv ℝ (fun y' : Point m => f (hat u ι s y')) y =
      (fderiv ℝ f (hat u ι s y)).comp (ss (m + 1) s • ι.toContinuousLinearMap) :=
    (hdf.comp y hpath).fderiv
  rw [← fderiv_eq_inner_gradient, ← fderiv_eq_inner_gradient, h]
  simp

/-- Cauchy–Schwarz for the gradient along a fiber. -/
theorem fiber_bound (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0) {v : Point (m + 1)}
    {g : Point m} {σ : ℝ} (hσ : σ ^ 2 ≤ 1) (hg : ∀ z : Point m, ⟪g, z⟫ = σ * ⟪v, ι z⟫)
    {η : Point m} (hη : ‖η‖ = 1) :
    ‖g‖ ^ 2 - ⟪g, η⟫ ^ 2 ≤ ‖v‖ ^ 2 - ⟪v, u⟫ ^ 2 - ⟪v, ι η⟫ ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ⟪v, u⟫ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ⟪v, ι η⟫ := ⟨_, rfl⟩
  have hvv : ⟪v, v⟫ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
  have hvu : ⟪v, u⟫ = A := hA.symm
  have huv : ⟪u, v⟫ = A := by rw [real_inner_comm, hA]
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hve : ⟪v, ι η⟫ = B := hB.symm
  have hev : ⟪ι η, v⟫ = B := by rw [real_inner_comm, hB]
  have hue : ⟪u, ι η⟫ = 0 := hι η
  have heu : ⟪ι η, u⟫ = 0 := by rw [real_inner_comm, hι η]
  have hee : ⟪ι η, ι η⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ι.norm_map, hη, one_pow]
  obtain ⟨q, hq⟩ : ∃ q : Point (m + 1), q = v - A • u - B • ι η := ⟨_, rfl⟩
  have hq2 : ‖q‖ ^ 2 = ‖v‖ ^ 2 - A ^ 2 - B ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hvv, hvu, huv, huu, hve, hev, hue, heu, hee]
    ring
  have hvz : ∀ z : Point m, ⟪v, ι z⟫ = ⟪q, ι z⟫ + B * ⟪η, z⟫ := fun z => by
    rw [hq, inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, hι z,
      ι.inner_map_map]
    ring
  obtain ⟨g', hg'⟩ : ∃ g' : Point m, g' = g - (σ * B) • η := ⟨_, rfl⟩
  have hg'z : ∀ z : Point m, ⟪g', z⟫ = σ * ⟪q, ι z⟫ := fun z => by
    rw [hg', inner_sub_left, real_inner_smul_left, hg z, hvz z]
    ring
  have hgη : ⟪g, η⟫ = σ * B := by rw [hg η, hB]
  have hg'2 : ‖g'‖ ^ 2 = ‖g‖ ^ 2 - ⟪g, η⟫ ^ 2 := by
    rw [hg', norm_sub_sq_real, real_inner_smul_right, norm_smul, hη, hgη, Real.norm_eq_abs,
      mul_one, sq_abs]
    ring
  have h1 : ‖g'‖ * ‖g'‖ ≤ |σ| * ‖q‖ * ‖g'‖ := by
    have h := hg'z g'
    rw [real_inner_self_eq_norm_sq] at h
    rw [← sq, h]
    calc σ * ⟪q, ι g'⟫ ≤ |σ * ⟪q, ι g'⟫| := le_abs_self _
      _ = |σ| * |⟪q, ι g'⟫| := abs_mul _ _
      _ ≤ |σ| * (‖q‖ * ‖ι g'‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
      _ = |σ| * ‖q‖ * ‖g'‖ := by rw [ι.norm_map, mul_assoc]
  have h2 : ‖g'‖ ≤ |σ| * ‖q‖ := by
    rcases eq_or_lt_of_le (norm_nonneg g') with h0 | hpos
    · rw [← h0]
      positivity
    · exact le_of_mul_le_mul_right h1 hpos
  have h3 : ‖g'‖ ^ 2 ≤ σ ^ 2 * ‖q‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg g') h2 2
    rwa [mul_pow, sq_abs] at h
  rw [← hA, ← hB, ← hg'2, ← hq2]
  nlinarith [mul_nonneg (sub_nonneg.mpr hσ) (sq_nonneg ‖q‖)]

/-- The tangential gradient of the restriction to a fiber is controlled by the part of the
tangential gradient orthogonal to the meridian. -/
theorem tangentGrad_fib_le (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0) {f : Point (m + 1) → ℝ}
    (hf : ContDiff ℝ 1 f) (s : ℝ) (η : Sph m) :
    ‖tangentGrad (fun y : Point m => f (hat u ι s y)) η‖ ^ 2 ≤
      ‖tangentGrad f (hat u ι s η)‖ ^ 2 -
        ⟪gradient f (hat u ι s η), mer u ι s η⟫ ^ 2 := by
  have hη : ‖(η : Point m)‖ = 1 := norm_eq_of_mem_sphere η
  obtain ⟨v, hv⟩ : ∃ v : Point (m + 1), v = gradient f (hat u ι s η) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Point m, g = gradient (fun y : Point m => f (hat u ι s y)) η :=
    ⟨_, rfl⟩
  have hfb := fiber_bound hu hι (v := v) (g := g) (ss_sq_le (m + 1) s)
    (fun z => by rw [hv, hg]; exact inner_gradient_fib hf s η z) hη
  have hL : ‖tangentGrad (fun y : Point m => f (hat u ι s y)) η‖ ^ 2 =
      ‖g‖ ^ 2 - ⟪g, (η : Point m)⟫ ^ 2 := by
    rw [norm_tangentGrad_sq]
    unfold radD
    rw [hη, div_one, hg]
  have hR : ‖tangentGrad f (hat u ι s η)‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, hat u ι s η⟫ ^ 2 := by
    rw [norm_tangentGrad_sq]
    unfold radD
    rw [norm_hat hu hι s hη, div_one, hv]
  have h1 : ⟪v, hat u ι s η⟫ = cc (m + 1) s * ⟪v, u⟫ + ss (m + 1) s * ⟪v, ι η⟫ := by
    unfold hat
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have h2 : ⟪v, mer u ι s η⟫ = ss (m + 1) s * ⟪v, u⟫ - cc (m + 1) s * ⟪v, ι η⟫ := by
    unfold mer
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
  rw [hL, hR, ← hv, h1, h2]
  have h3 := cc_sq_add_ss_sq (m + 1) s
  have h4 : (cc (m + 1) s * ⟪v, u⟫ + ss (m + 1) s * ⟪v, ι η⟫) ^ 2 +
      (ss (m + 1) s * ⟪v, u⟫ - cc (m + 1) s * ⟪v, ι η⟫) ^ 2 =
      (cc (m + 1) s ^ 2 + ss (m + 1) s ^ 2) * (⟪v, u⟫ ^ 2 + ⟪v, ι η⟫ ^ 2) := by ring
  rw [h3, one_mul] at h4
  linarith

theorem mer_sq_le (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0) {f : Point (m + 1) → ℝ}
    (hf : ContDiff ℝ 1 f) (s : ℝ) (η : Sph m) :
    ⟪gradient f (hat u ι s η), mer u ι s η⟫ ^ 2 ≤ ‖tangentGrad f (hat u ι s η)‖ ^ 2 := by
  have h := tangentGrad_fib_le hu hι hf s η
  have h0 := sq_nonneg ‖tangentGrad (fun y : Point m => f (hat u ι s y)) η‖
  linarith

theorem BM_G1 (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0) {f : Point (m + 1) → ℝ}
    (hf : ContDiff ℝ 1 f) :
    BM (fun p : ℝ × Sph m =>
      ⟪gradient f (hat u ι p.1 (p.2 : Point m)), mer u ι p.1 (p.2 : Point m)⟫ ^ 2) := by
  obtain ⟨C, -, hC⟩ := exists_gradient_bound hf
  refine ⟨((((continuous_gradient hf).comp continuous_hat).inner continuous_mer).pow
    2).measurable, C ^ 2, fun p => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  exact (mer_sq_le hu hι hf p.1 p.2).trans
    (hC _ (norm_hat hu hι p.1 (norm_eq_of_mem_sphere p.2)).le)

theorem BM_Gh (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0) {f : Point (m + 1) → ℝ}
    (hf : ContDiff ℝ 1 f) :
    BM (fun p : ℝ × Sph m => ‖tangentGrad f (hat u ι p.1 (p.2 : Point m))‖ ^ 2) :=
  BM_nu_hat (g := fun x : Point (m + 1) => ‖tangentGrad f x‖ ^ 2) (BM_tangentGrad_nu hf) hu hι

end Fibers

/-! ### Lifting along the latitude -/

section Lift

variable {ϱ : ℝ → ℝ} {t β C17 : ℝ} {m : ℕ} {u : Point (m + 1)}
  {ι : Point m →ₗᵢ[ℝ] Point (m + 1)}

theorem continuous_slice_dir {f : Point (m + 1) → ℝ} (hf : ContDiff ℝ 1 f) (η : Sph m) :
    Continuous (fun s : ℝ => ⟪gradient f (hat u ι s η), mer u ι s η⟫) := by
  have h : Continuous (fun p : ℝ × Sph m =>
      ⟪gradient f (hat u ι p.1 (p.2 : Point m)), mer u ι p.1 (p.2 : Point m)⟫) :=
    ((continuous_gradient hf).comp continuous_hat).inner continuous_mer
  have h2 := h.comp (Continuous.prodMk_left η)
  exact h2

/-- The log-Sobolev inequality along a meridian. -/
theorem slice_lsi (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0) (H : HQ ϱ (m + 1) t β C17)
    (hZ1 : 1 ≤ angZ ϱ (m + 1) t β) {f : Point (m + 1) → ℝ} (hf : ContDiff ℝ 1 f) (η : Sph m) :
    Ent (muB ϱ (m + 1) t β) (fun s => f (hat u ι s η) ^ 2) ≤
      4 * ((536 + 162 * C17) / ((m + 1 : ℕ) : ℝ) * (Real.exp (t ^ 2 / 2) / t)) *
        ∫ s, ⟪gradient f (hat u ι s η), mer u ι s η⟫ ^ 2 ∂(muB ϱ (m + 1) t β) := by
  have hd : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := H.d_pos
  have hB0 : 0 ≤ (536 + 162 * C17) / ((m + 1 : ℕ) : ℝ) * (Real.exp (t ^ 2 / 2) / t) := by
    have h1 := H.hC17
    have h2 := H.t_pos
    positivity
  have hW := continuous_slice_dir (u := u) (ι := ι) hf η
  have hG1 : BM (fun s : ℝ => ⟪gradient f (hat u ι s η), mer u ι s η⟫ ^ 2) :=
    (BM_G1 hu hι hf).slice_right η
  have hG : BM (fun s : ℝ => f (hat u ι s η)) := (BM_hat hf.continuous hu hι).slice_right η
  have hac : ContinuousOn (fun s : ℝ => ((m + 1 : ℕ) : ℝ) - s ^ 2)
      (Set.Ioo (-Real.sqrt ((m + 1 : ℕ) : ℝ)) (Real.sqrt ((m + 1 : ℕ) : ℝ))) :=
    (by fun_prop : Continuous fun s : ℝ => ((m + 1 : ℕ) : ℝ) - s ^ 2).continuousOn
  have hapos : ∀ s ∈ Set.Ioo (-Real.sqrt ((m + 1 : ℕ) : ℝ)) (Real.sqrt ((m + 1 : ℕ) : ℝ)),
      0 < (fun s : ℝ => ((m + 1 : ℕ) : ℝ) - s ^ 2) s := fun s hs => by
    have h := sq_lt_of_abs_lt_sqrt hd.le (abs_lt.mpr hs)
    show 0 < ((m + 1 : ℕ) : ℝ) - s ^ 2
    linarith
  have haeven : ∀ s : ℝ, (fun s : ℝ => ((m + 1 : ℕ) : ℝ) - s ^ 2) (-s) =
      (fun s : ℝ => ((m + 1 : ℕ) : ℝ) - s ^ 2) s := fun s => by
    show ((m + 1 : ℕ) : ℝ) - (-s) ^ 2 = ((m + 1 : ℕ) : ℝ) - s ^ 2
    rw [neg_sq]
  have hdG : ContinuousOn (fun s : ℝ => 1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) * ss (m + 1) s) *
      ⟪gradient f (hat u ι s η), mer u ι s η⟫)
      (Set.Ioo (-Real.sqrt ((m + 1 : ℕ) : ℝ)) (Real.sqrt ((m + 1 : ℕ) : ℝ))) := by
    refine ContinuousOn.mul (ContinuousOn.div continuousOn_const
      (continuousOn_const.mul (continuous_ss (m + 1)).continuousOn) fun s hs => ?_)
      hW.continuousOn
    exact (mul_pos H.sqrt_pos (ss_pos hd (abs_lt.mpr hs))).ne'
  have h := lsi_one_dim (ℓ := Real.sqrt ((m + 1 : ℕ) : ℝ)) H.sqrt_pos hB0
    (ρ := rhoB ϱ (m + 1) t β) (a := fun s : ℝ => ((m + 1 : ℕ) : ℝ) - s ^ 2)
    (G := fun s : ℝ => f (hat u ι s η))
    (dG := fun s : ℝ => 1 / (Real.sqrt ((m + 1 : ℕ) : ℝ) * ss (m + 1) s) *
      ⟪gradient f (hat u ι s η), mer u ι s η⟫)
    (E := fun s : ℝ => ⟪gradient f (hat u ι s η), mer u ι s η⟫ ^ 2 * rhoB ϱ (m + 1) t β s)
    H.rhoB_meas H.rhoB_contOn (fun s hs => H.rhoB_pos hZ1 hs) (fun s hs => H.rhoB_out hs)
    H.rhoB_even H.rhoB_integrable (H.rhoB_integral hZ1) hac hapos haeven
    (fun x hx => H.hBx hZ1 hx) hG
    (fun s hs => hasDerivAt_slice hd hf u (ι η) (abs_lt.mpr hs)) hdG
    (hG1.mul_integrable H.rhoB_integrable)
    (fun s => mul_nonneg (sq_nonneg _) (H.rhoB_nonneg hZ1 s))
    (fun s hs => slice_energy hd (abs_lt.mpr hs) _ _)
  rw [H.integral_muB hZ1]
  exact h

/-- The log-Sobolev inequality on a fiber of the latitude. -/
theorem fiber_lsi (hm : 1 ≤ m) (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0)
    (hS : ∀ g : Point m → ℝ, ContDiff ℝ 1 g →
      Ent (sphereUnif m) (fun η : Sph m => g η ^ 2) ≤
        300 / m * ∫ η : Sph m, ‖tangentGrad g η‖ ^ 2 ∂(sphereUnif m))
    {f : Point (m + 1) → ℝ} (hf : ContDiff ℝ 1 f) (s : ℝ) :
    Ent (sphereUnif m) (fun η : Sph m => f (hat u ι s η) ^ 2) ≤
      300 / m * ∫ η : Sph m, (‖tangentGrad f (hat u ι s η)‖ ^ 2 -
        ⟪gradient f (hat u ι s η), mer u ι s η⟫ ^ 2) ∂(sphereUnif m) := by
  have := sphereUnif_isProbabilityMeasure hm
  have hfib : ContDiff ℝ 1 (fun y : Point m => f (hat u ι s y)) := by
    unfold hat
    exact hf.comp (contDiff_const.add (ι.toContinuousLinearMap.contDiff.const_smul _))
  have h1 := hS _ hfib
  have h2 : ∫ η : Sph m, ‖tangentGrad (fun y : Point m => f (hat u ι s y)) η‖ ^ 2
        ∂(sphereUnif m) ≤
      ∫ η : Sph m, (‖tangentGrad f (hat u ι s η)‖ ^ 2 -
        ⟪gradient f (hat u ι s η), mer u ι s η⟫ ^ 2) ∂(sphereUnif m) :=
    integral_mono ((BM_tangentGrad_sphere hfib).integrable _)
      ((((BM_Gh hu hι hf).sub (BM_G1 hu hι hf)).slice_left s).integrable _)
      (fun η => tangentGrad_fib_le hu hι hf s η)
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- A function on the sphere times the angular weight, as a function on the ambient space. -/
noncomputable def wk (ϱ : ℝ → ℝ) (t β : ℝ) {n : ℕ} (u : Point n) (g : Point n → ℝ)
    (x : Point n) : ℝ :=
  g x * Real.exp (β * hinge ϱ t (Real.sqrt n * ⟪u, x⟫))

/-- The tilted angular law in latitude–fiber coordinates. -/
theorem integral_angLaw_hat (hm : 1 ≤ m) (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0)
    (hmp : MeasurePreserving (fun p : ℝ × Point m => p.1 • u + ι p.2) (volume.prod volume) volume)
    (hmap : (gamma0 (m + 1)).map (lat (m + 1) u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity (m + 1) s)))
    (H : HQ ϱ (m + 1) t β C17) (hZ1 : 1 ≤ angZ ϱ (m + 1) t β)
    {g : Point (m + 1) → ℝ} (hg : BM (fun x : Point (m + 1) => g (nu x))) :
    ∫ θ : Sph (m + 1), g θ ∂(angLaw ϱ (m + 1) t β u) =
      ∫ p : ℝ × Sph m, g (hat u ι p.1 (p.2 : Point m))
        ∂((muB ϱ (m + 1) t β).prod (sphereUnif m)) := by
  have := sphereUnif_isProbabilityMeasure hm
  have := H.muB_prob hZ1
  have hgP := BM_nu_hat hg hu hι
  have hk : BM (fun x : Point (m + 1) => wk ϱ t β u g (nu x)) :=
    hg.mul (H.BM_exp.comp_measurable
      (measurable_const.mul (measurable_const.inner measurable_nu)))
  have h1 : ∫ θ : Sph (m + 1), g θ ∂(angLaw ϱ (m + 1) t β u) =
      (∫ θ : Sph (m + 1), wk ϱ t β u g θ ∂(sphereUnif (m + 1))) / angZ ϱ (m + 1) t β := by
    rw [integral_angLaw H.hingeOK β (fun θ : Sph (m + 1) => g θ),
      angNorm_eq_angZ (by omega) H.hingeOK hmap β]
    rfl
  have h2 := sphere_product hm hu hι hmp hmap hk
  have h3 : ∀ s : ℝ, (∫ η : Sph m, wk ϱ t β u g (hat u ι s η) ∂(sphereUnif m)) *
      latDensity (m + 1) s =
      (∫ η : Sph m, g (hat u ι s η) ∂(sphereUnif m)) * tw ϱ (m + 1) t β s := fun s => by
    by_cases hs : |s| < Real.sqrt ((m + 1 : ℕ) : ℝ)
    · have hks : ∀ η : Sph m, wk ϱ t β u g (hat u ι s η) =
          g (hat u ι s η) * Real.exp (β * hinge ϱ t s) := fun η => by
        have e : Real.sqrt ((m + 1 : ℕ) : ℝ) * (s / Real.sqrt ((m + 1 : ℕ) : ℝ)) = s := by
          field_simp
        unfold wk
        rw [inner_hat hu hι, cc_of_abs_le H.d_pos hs.le, e]
      simp_rw [hks]
      rw [integral_mul_const]
      unfold tw
      ring
    · rw [not_lt] at hs
      unfold tw
      rw [latDensity_eq_zero hs, mul_zero, mul_zero, mul_zero]
  rw [h1, h2, integral_prod _ (hgP.integrable _), H.integral_muB hZ1, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun s => ?_)
  show (∫ η : Sph m, wk ϱ t β u g (hat u ι s η) ∂(sphereUnif m)) * latDensity (m + 1) s /
      angZ ϱ (m + 1) t β =
    (∫ η : Sph m, g (hat u ι s η) ∂(sphereUnif m)) * rhoB ϱ (m + 1) t β s
  rw [h3 s]
  unfold rhoB
  rw [mul_div_assoc]

/-- The log-Sobolev inequality for the tilted angular law on the unit sphere. -/
theorem lsi_unit (hm : 1 ≤ m) (hu : ‖u‖ = 1) (hι : ∀ w, ⟪u, ι w⟫ = 0)
    (hmp : MeasurePreserving (fun p : ℝ × Point m => p.1 • u + ι p.2) (volume.prod volume) volume)
    (hmap : (gamma0 (m + 1)).map (lat (m + 1) u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity (m + 1) s)))
    (H : HQ ϱ (m + 1) t β C17) (hZ1 : 1 ≤ angZ ϱ (m + 1) t β)
    (hS : ∀ g : Point m → ℝ, ContDiff ℝ 1 g →
      Ent (sphereUnif m) (fun η : Sph m => g η ^ 2) ≤
        300 / m * ∫ η : Sph m, ‖tangentGrad g η‖ ^ 2 ∂(sphereUnif m))
    {f : Point (m + 1) → ℝ} (hf : ContDiff ℝ 1 f) {K : ℝ}
    (hK1 : 4 * ((536 + 162 * C17) / ((m + 1 : ℕ) : ℝ) * (Real.exp (t ^ 2 / 2) / t)) ≤ K)
    (hK2 : 300 / (m : ℝ) ≤ K) :
    Ent (angLaw ϱ (m + 1) t β u) (fun θ : Sph (m + 1) => f θ ^ 2) ≤
      K * ∫ θ : Sph (m + 1), ‖tangentGrad f θ‖ ^ 2 ∂(angLaw ϱ (m + 1) t β u) := by
  have := sphereUnif_isProbabilityMeasure hm
  have := H.muB_prob hZ1
  have hF : BM (fun p : ℝ × Sph m => f (hat u ι p.1 (p.2 : Point m)) ^ 2) :=
    (BM_hat hf.continuous hu hι).sq
  have hG1 := BM_G1 hu hι hf
  have hGh := BM_Gh hu hι hf
  have e1 := integral_angLaw_hat hm hu hι hmp hmap H hZ1 (g := fun x => f x ^ 2)
    (BM_comp_nu hf.continuous).sq
  have e2 := integral_angLaw_hat hm hu hι hmp hmap H hZ1
    (g := fun x => f x ^ 2 * Real.log (f x ^ 2)) (BM_comp_nu hf.continuous).sq.mul_log
  have e3 := integral_angLaw_hat hm hu hι hmp hmap H hZ1 (g := fun x => ‖tangentGrad f x‖ ^ 2)
    (BM_tangentGrad_nu hf)
  have hEnt : Ent (angLaw ϱ (m + 1) t β u) (fun θ : Sph (m + 1) => f θ ^ 2) =
      Ent ((muB ϱ (m + 1) t β).prod (sphereUnif m))
        (fun p : ℝ × Sph m => f (hat u ι p.1 (p.2 : Point m)) ^ 2) := by
    unfold Ent
    rw [e1, e2]
  have hT := Ent_prod_le (μ := muB ϱ (m + 1) t β) (ν := sphereUnif m) hF (fun p => sq_nonneg _)
  have hI3 : ∫ η : Sph m, Ent (muB ϱ (m + 1) t β) (fun s => f (hat u ι s η) ^ 2)
        ∂(sphereUnif m) ≤
      ∫ η : Sph m, K * ∫ s, ⟪gradient f (hat u ι s η), mer u ι s η⟫ ^ 2
        ∂(muB ϱ (m + 1) t β) ∂(sphereUnif m) :=
    integral_mono (hF.Ent_left.integrable _) ((hG1.integral_left.const_mul K).integrable _)
      (fun η => (slice_lsi hu hι H hZ1 hf η).trans
        (mul_le_mul_of_nonneg_right hK1 (integral_nonneg fun s => sq_nonneg _)))
  have hI4 : ∫ s, Ent (sphereUnif m) (fun η : Sph m => f (hat u ι s η) ^ 2)
        ∂(muB ϱ (m + 1) t β) ≤
      ∫ s, K * ∫ η : Sph m, (‖tangentGrad f (hat u ι s η)‖ ^ 2 -
        ⟪gradient f (hat u ι s η), mer u ι s η⟫ ^ 2) ∂(sphereUnif m) ∂(muB ϱ (m + 1) t β) :=
    integral_mono (hF.Ent_right.integrable _)
      (((hGh.sub hG1).integral_right.const_mul K).integrable _)
      (fun s => (fiber_lsi hm hu hι hS hf s).trans
        (mul_le_mul_of_nonneg_right hK2
          (integral_nonneg fun η => sub_nonneg.mpr (mer_sq_le hu hι hf s η))))
  have hF1 : ∫ η : Sph m, K * ∫ s, ⟪gradient f (hat u ι s η), mer u ι s η⟫ ^ 2
        ∂(muB ϱ (m + 1) t β) ∂(sphereUnif m) =
      K * ∫ p : ℝ × Sph m, ⟪gradient f (hat u ι p.1 (p.2 : Point m)),
        mer u ι p.1 (p.2 : Point m)⟫ ^ 2 ∂((muB ϱ (m + 1) t β).prod (sphereUnif m)) := by
    rw [integral_const_mul, integral_prod_symm _ (hG1.integrable _)]
  have hF2 : ∫ s, K * ∫ η : Sph m, (‖tangentGrad f (hat u ι s η)‖ ^ 2 -
        ⟪gradient f (hat u ι s η), mer u ι s η⟫ ^ 2) ∂(sphereUnif m) ∂(muB ϱ (m + 1) t β) =
      K * (∫ p : ℝ × Sph m, ‖tangentGrad f (hat u ι p.1 (p.2 : Point m))‖ ^ 2
          ∂((muB ϱ (m + 1) t β).prod (sphereUnif m)) -
        ∫ p : ℝ × Sph m, ⟪gradient f (hat u ι p.1 (p.2 : Point m)),
          mer u ι p.1 (p.2 : Point m)⟫ ^ 2 ∂((muB ϱ (m + 1) t β).prod (sphereUnif m))) := by
    rw [integral_const_mul, ← integral_sub (hGh.integrable _) (hG1.integrable _),
      integral_prod _ ((hGh.sub hG1).integrable _)]
  rw [hEnt, e3]
  linarith

end Lift

/-! ### Scaling, constants and the conclusion -/

section Final

variable {ϱ : ℝ → ℝ} {t : ℝ}

theorem gradient_comp_smul {n : ℕ} {f : Point n → ℝ} (hf : Differentiable ℝ f) (r : ℝ)
    (x : Point n) : gradient (fun y : Point n => f (r • y)) x = r • gradient f (r • x) := by
  have h1 : HasFDerivAt f (fderiv ℝ f (r • x)) (r • x) := (hf _).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Point n => r • y) (r • ContinuousLinearMap.id ℝ (Point n)) x :=
    (hasFDerivAt_id x).const_smul r
  have h3 := h1.comp x h2
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (h3.congr_fderiv ?_))
  ext v
  show fderiv ℝ f (r • x) (r • v) = ⟪r • gradient f (r • x), v⟫
  rw [map_smul, fderiv_eq_inner_gradient, real_inner_smul_left, smul_eq_mul]

theorem tangentGrad_comp_smul {n : ℕ} {f : Point n → ℝ} (hf : Differentiable ℝ f) {r : ℝ}
    (hr : r ≠ 0) (x : Point n) :
    tangentGrad (fun y : Point n => f (r • y)) x = r • tangentGrad f (r • x) := by
  unfold tangentGrad
  rw [gradient_comp_smul hf, real_inner_smul_left, real_inner_smul_right, norm_smul, smul_sub,
    smul_smul, smul_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  congr 2
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    field_simp

theorem ent_scaled {d : ℕ} {u : Point d} {f : Point d → ℝ} (hf : Continuous f) (β r : ℝ) :
    ent (scaledAngLaw ϱ d t β r u) (fun x => f x ^ 2) =
      Ent (angLaw ϱ d t β u) (fun θ : Sph d => f (r • (θ : Point d)) ^ 2) := by
  have h1 : Measurable (fun x : Point d => f x ^ 2) := (hf.pow 2).measurable
  have h2 : Measurable (fun x : Point d => f x ^ 2 * Real.log (f x ^ 2)) :=
    h1.mul (Real.measurable_log.comp h1)
  rw [ent_eq_Ent]
  unfold Ent
  rw [integral_scaledAngLaw h1 β r, integral_scaledAngLaw h2 β r]

/-- From the unit sphere to the sphere of radius `r`. -/
theorem lsi_scaled {d : ℕ} {u : Point d} {β : ℝ} {f : Point d → ℝ} (hf : ContDiff ℝ 1 f)
    {r : ℝ} (hr : 0 < r) {K α : ℝ}
    (hunit : ∀ g : Point d → ℝ, ContDiff ℝ 1 g →
      Ent (angLaw ϱ d t β u) (fun θ : Sph d => g θ ^ 2) ≤
        K * ∫ θ : Sph d, ‖tangentGrad g θ‖ ^ 2 ∂(angLaw ϱ d t β u))
    (hK : K * r ^ 2 ≤ 2 / α) :
    ent (scaledAngLaw ϱ d t β r u) (fun x => f x ^ 2) ≤
      2 / α * ∫ x, ‖tangentGrad f x‖ ^ 2 ∂(scaledAngLaw ϱ d t β r u) := by
  have hg : ContDiff ℝ 1 (fun y : Point d => f (r • y)) :=
    hf.comp (contDiff_id.const_smul r)
  have h := hunit _ hg
  have hT : ∀ θ : Sph d, ‖tangentGrad (fun y : Point d => f (r • y)) θ‖ ^ 2 =
      r ^ 2 * ‖tangentGrad f (r • (θ : Point d))‖ ^ 2 := fun θ => by
    rw [tangentGrad_comp_smul (hf.differentiable one_ne_zero) hr.ne', norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
  simp_rw [hT] at h
  rw [integral_const_mul] at h
  rw [ent_scaled hf.continuous, integral_scaledAngLaw (measurable_tangentGrad_sq hf)]
  have hI : 0 ≤ ∫ θ : Sph d, ‖tangentGrad f (r • (θ : Point d))‖ ^ 2 ∂(angLaw ϱ d t β u) :=
    integral_nonneg fun θ => sq_nonneg _
  calc Ent (angLaw ϱ d t β u) (fun θ : Sph d => f (r • (θ : Point d)) ^ 2)
      ≤ K * (r ^ 2 * ∫ θ : Sph d, ‖tangentGrad f (r • (θ : Point d))‖ ^ 2
          ∂(angLaw ϱ d t β u)) := h
    _ = K * r ^ 2 * ∫ θ : Sph d, ‖tangentGrad f (r • (θ : Point d))‖ ^ 2
          ∂(angLaw ϱ d t β u) := by ring
    _ ≤ 2 / α * ∫ θ : Sph d, ‖tangentGrad f (r • (θ : Point d))‖ ^ 2
          ∂(angLaw ϱ d t β u) := mul_le_mul_of_nonneg_right hK hI

/-- At `β = 0` the angular law is the uniform measure. -/
theorem integral_angLaw_zero {d : ℕ} {u : Point d} (hd : 1 ≤ d) (h : HingeOK ϱ t)
    (g : Sph d → ℝ) : ∫ θ, g θ ∂(angLaw ϱ d t 0 u) = ∫ θ, g θ ∂(sphereUnif d) := by
  have := sphereUnif_isProbabilityMeasure hd
  have hw : ∀ θ : Sph d, angWeight ϱ d t 0 u θ = 1 := fun θ => by
    rw [angWeight_eq, zero_mul, Real.exp_zero]
  have hN : angNorm ϱ d t u 0 = 1 := by
    unfold angNorm
    simp_rw [hw]
    rw [integral_const, probReal_univ, one_smul]
  rw [integral_angLaw h, hN, div_one]
  simp_rw [hw, mul_one]

theorem latDensity_integral {d : ℕ} {u : Point d} (hd : 2 ≤ d)
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s))) :
    ∫ s, latDensity d s = 1 := by
  have := gamma0_isProbabilityMeasure d
  have h := integral_comp_lat hmap (latDensity_nonneg hd) (f := fun _ => (1 : ℝ))
    measurable_const
  rw [integral_const, probReal_univ, one_smul] at h
  simp only [one_mul] at h
  exact h.symm

theorem resistance_ge {d : ℕ} {u : Point d} {cm cp : ℝ} (ht : 0 < t) (hcm : 0 < cm)
    (hlo : cm * (Real.exp (-t ^ 2 / 2) / t) ≤ capTail d u t)
    (hhi : capTail d u t ≤ cp * (Real.exp (-t ^ 2 / 2) / t)) :
    Real.exp (t ^ 2 / 2) / t ≤ cp * resistance d u t := by
  have hT : 0 < capTail d u t := lt_of_lt_of_le (by positivity) hlo
  have hE : 0 < Real.exp (t ^ 2 / 2) / t := by positivity
  have e : Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    have : t ^ 2 / 2 + -t ^ 2 / 2 = 0 := by ring
    rw [this, Real.exp_zero]
  unfold resistance
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  calc Real.exp (t ^ 2 / 2) / t * (capTail d u t * t ^ 2)
      ≤ Real.exp (t ^ 2 / 2) / t * (cp * (Real.exp (-t ^ 2 / 2) / t) * t ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhi (sq_nonneg t)) hE.le
    _ = cp * (Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2 / 2)) := by
        field_simp
    _ = cp := by rw [e, mul_one]

theorem exists_radialCutoff : ∃ χ : ℝ → ℝ, IsRadialCutoff χ := by
  let φ : ContDiffBump (33 / 40 : ℝ) := ⟨1 / 5, 3 / 10, by norm_num, by norm_num⟩
  have hrOut : φ.rOut = 3 / 10 := rfl
  have hrIn : φ.rIn = 1 / 5 := rfl
  refine ⟨φ, ⟨φ.contDiff, fun r => ⟨φ.nonneg, φ.le_one⟩, ?_, ?_⟩⟩
  · rw [φ.tsupport_eq, hrOut]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    have h := abs_le.mp hx
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · intro r hr
    refine φ.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, hrIn, abs_le]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩

/-- The log-Sobolev inequality on the unit sphere, with the constant expressed through
the resistance. -/
theorem unit_general {m : ℕ} {u : Point (m + 1)} {β C17 cp R : ℝ} (hm : 1 ≤ m)
    (hu : ‖u‖ = 1) (H : HQ ϱ (m + 1) t β C17) (hZ1 : 1 ≤ angZ ϱ (m + 1) t β)
    (hmap : (gamma0 (m + 1)).map (lat (m + 1) u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity (m + 1) s)))
    (hS : ∀ g : Point m → ℝ, ContDiff ℝ 1 g →
      Ent (sphereUnif m) (fun η : Sph m => g η ^ 2) ≤
        300 / m * ∫ η : Sph m, ‖tangentGrad g η‖ ^ 2 ∂(sphereUnif m))
    (hR : Real.exp (t ^ 2 / 2) / t ≤ cp * R)
    (g : Point (m + 1) → ℝ) (hg : ContDiff ℝ 1 g) :
    Ent (angLaw ϱ (m + 1) t β u) (fun θ : Sph (m + 1) => g θ ^ 2) ≤
      4 * (536 + 162 * C17) * cp * R / ((m + 1 : ℕ) : ℝ) *
        ∫ θ : Sph (m + 1), ‖tangentGrad g θ‖ ^ 2 ∂(angLaw ϱ (m + 1) t β u) := by
  obtain ⟨ι, hι, hmp⟩ := exists_frame m u hu
  have hd : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := H.d_pos
  have hC := H.hC17
  refine lsi_unit hm hu hι hmp hmap H hZ1 hS hg ?_ ?_
  · have e : 4 * ((536 + 162 * C17) / ((m + 1 : ℕ) : ℝ) * (Real.exp (t ^ 2 / 2) / t)) =
        4 * (536 + 162 * C17) * (Real.exp (t ^ 2 / 2) / t) / ((m + 1 : ℕ) : ℝ) := by ring
    rw [e, mul_assoc (4 * (536 + 162 * C17)) cp R]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by positivity)) hd.le
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hdm : ((m + 1 : ℕ) : ℝ) = m + 1 := by push_cast; ring
    have hE1 := one_le_exp_div H
    have hcpR : 1 ≤ cp * R := hE1.trans hR
    have hX : 600 ≤ 4 * (536 + 162 * C17) * cp * R := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 536 + 162 * C17) (sub_nonneg.mpr hcpR)]
    calc 300 / (m : ℝ) ≤ 600 / ((m + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hm0 hd, hdm]
          nlinarith
      _ ≤ 4 * (536 + 162 * C17) * cp * R / ((m + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hX hd.le

/-- The tilted angular laws on the sphere of radius `r`. -/
theorem scaled_general {m : ℕ} {u : Point (m + 1)} {β C17 cp R : ℝ} (hm : 1 ≤ m)
    (hu : ‖u‖ = 1) (H : HQ ϱ (m + 1) t β C17) (hZ1 : 1 ≤ angZ ϱ (m + 1) t β)
    (hmap : (gamma0 (m + 1)).map (lat (m + 1) u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity (m + 1) s)))
    (hS : ∀ g : Point m → ℝ, ContDiff ℝ 1 g →
      Ent (sphereUnif m) (fun η : Sph m => g η ^ 2) ≤
        300 / m * ∫ η : Sph m, ‖tangentGrad g η‖ ^ 2 ∂(sphereUnif m))
    (hcp : 0 < cp) (hR : Real.exp (t ^ 2 / 2) / t ≤ cp * R) (hRpos : 0 < R)
    {r : ℝ} (hr : 0 < r) {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ 2 / (4 * (536 + 162 * C17) * cp)) :
    SatisfiesLSISphere (scaledAngLaw ϱ (m + 1) t β r u)
      (c * ((m + 1 : ℕ) : ℝ) / (r ^ 2 * R)) := by
  intro f hf
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hd : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := H.d_pos
  have hC := H.hC17
  have hCK : 0 < 4 * (536 + 162 * C17) * cp := by positivity
  have hcCK : c * (4 * (536 + 162 * C17) * cp) ≤ 2 := (le_div_iff₀ hCK).mp hc
  refine lsi_scaled hf1 hr (fun g hg => unit_general hm hu H hZ1 hmap hS hR g hg) ?_
  rw [div_div_eq_mul_div, le_div_iff₀ (by positivity)]
  have e : 4 * (536 + 162 * C17) * cp * R / ((m + 1 : ℕ) : ℝ) * r ^ 2 *
      (c * ((m + 1 : ℕ) : ℝ)) = c * (4 * (536 + 162 * C17) * cp) * (r ^ 2 * R) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hcCK (by positivity)

/-- The uniform measure on the sphere of radius `r`. -/
theorem scaled_zero {d : ℕ} {u : Point d} (hd : 1 ≤ d) (h : HingeOK ϱ t)
    (hS : ∀ g : Point d → ℝ, ContDiff ℝ 1 g →
      Ent (sphereUnif d) (fun θ : Sph d => g θ ^ 2) ≤
        300 / d * ∫ θ : Sph d, ‖tangentGrad g θ‖ ^ 2 ∂(sphereUnif d))
    {r : ℝ} (hr : 0 < r) {c : ℝ} (hc0 : 0 < c) (hc : c ≤ 1 / 150) :
    SatisfiesLSISphere (scaledAngLaw ϱ d t 0 r u) (c * d / r ^ 2) := by
  intro f hf
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine lsi_scaled hf1 hr (K := 300 / d) (fun g hg => ?_) ?_
  · have h1 := hS g hg
    unfold Ent at h1 ⊢
    rw [integral_angLaw_zero hd h, integral_angLaw_zero hd h, integral_angLaw_zero hd h]
    exact h1
  · rw [div_div_eq_mul_div, le_div_iff₀ (by positivity)]
    have e : 300 / (d : ℝ) * r ^ 2 * (c * d) = 150 * c * (2 * r ^ 2) := by
      field_simp
      ring
    rw [e]
    have h150 : 150 * c ≤ 1 := by
      have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 150)).mp hc
      linarith
    nlinarith [sq_nonneg r]

end Final

section Main

/-- The conclusion for fixed `t`, `d`, `u` and `r`, from the properties of the hinge, of the
latitude density, of the cap tail and of the normalizers. -/
theorem main_step {ϱ : ℝ → ℝ} {t : ℝ} (ht : 4 ≤ t) {d : ℕ} {u : Point d} (hu : ‖u‖ = 1)
    {cm cp C17 c : ℝ} {n₀ : ℕ}
    (hcont : Continuous (hinge ϱ t)) (heven : ∀ s, hinge ϱ t (-s) = hinge ϱ t s)
    (hrange : ∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2)
    (hnear : ∀ s, |hinge ϱ t s - sharpHinge t s| ≤ 2 * eta)
    (hmap : (gamma0 d).map (lat d u) =
      volume.withDensity (fun s => ENNReal.ofReal (latDensity d s)))
    (hq_up : ∀ s, latDensity d s ≤ Real.exp (5 / d) * phi s)
    (hq_lo : ∀ s, |s| ≤ 3 * t → 0.99 * phi s ≤ latDensity d s ∧ latDensity d s ≤ 1.01 * phi s)
    (hcapLo : cm * (Real.exp (-t ^ 2 / 2) / t) ≤ capTail d u t)
    (hcapHi : capTail d u t ≤ cp * (Real.exp (-t ^ 2 / 2) / t))
    (hZ : ∀ β : ℝ, 0 ≤ β → β ≤ 1 → 1 ≤ angZ ϱ d t β ∧ angZ ϱ d t β ≤ 3.1)
    (h17a : ∀ M : ℝ, 1 ≤ M →
      ∫ y in (0 : ℝ)..M, Real.exp (y ^ 2 / 2) ≤ 2 * Real.exp (M ^ 2 / 2) / M)
    (hC17 : 0 < C17)
    (h17b : ∀ t : ℝ, 4 ≤ t → ∀ ym : ℝ, -t ≤ ym → ym ≤ t → ∀ yp : ℝ, ym ≤ yp →
      (∫ s in Set.Ioi yp, phi s) *
          (1 + (t ^ 2 - ym ^ 2) / 2 + Real.log (1 / ∫ s in Set.Ioi yp, phi s)) *
          (∫ y in ym..yp, Real.exp (y ^ 2 / 2)) ≤ C17 * (Real.exp (t ^ 2 / 2) / t))
    (hn₀ : ∀ n : ℕ, n₀ ≤ n → ∀ f : Point n → ℝ, ContDiff ℝ 1 f →
      Ent (sphereUnif n) (fun θ : Sph n => f θ ^ 2) ≤
        300 / n * ∫ θ : Sph n, ‖tangentGrad f θ‖ ^ 2 ∂(sphereUnif n))
    (hd18 : 18 * t ^ 2 ≤ (d : ℝ)) (hdn : n₀ + 1 ≤ d)
    (hcm : 0 < cm) (hcp : 0 < cp) (hc0 : 0 < c)
    (hc1 : c ≤ 2 / (4 * (536 + 162 * C17) * cp)) (hc2 : c ≤ 1 / 150)
    {r : ℝ} (hr : 0 < r) :
    (∀ β : ℝ, 0 ≤ β → β ≤ 1 →
      SatisfiesLSISphere (scaledAngLaw ϱ d t β r u) (c * d / (r ^ 2 * resistance d u t))) ∧
    SatisfiesLSISphere (scaledAngLaw ϱ d t 0 r u) (c * d / r ^ 2) := by
  have hd288 : (288 : ℝ) ≤ d := by nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by rintro rfl; norm_num at hd288)
  have hm : 1 ≤ m := by
    have h2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by linarith
    have h3 : 2 ≤ m + 1 := by exact_mod_cast h2
    omega
  have hOK : HingeOK ϱ t := ⟨hcont, hrange⟩
  have hq1 := latDensity_integral (by omega) hmap
  have hqi : Integrable (latDensity (m + 1)) := integrable_of_integral_eq_one hq1
  have htpos : 0 < t := by linarith
  have hRge := resistance_ge htpos hcm hcapLo hcapHi
  have hRpos : 0 < resistance (m + 1) u t := by
    have hT : 0 < capTail (m + 1) u t := lt_of_lt_of_le (by positivity) hcapLo
    unfold resistance
    positivity
  have hSm := hn₀ m (by omega)
  have hSd := hn₀ (m + 1) (by omega)
  refine ⟨fun β hβ0 hβ1 => ?_, scaled_zero (by omega) hOK hSd hr hc0 hc2⟩
  have H : HQ ϱ (m + 1) t β C17 :=
    ⟨ht, hβ0, hβ1, hd18, hcont, heven, hrange, hnear, hq_up, hq_lo, hqi, hq1,
      (hZ β hβ0 hβ1).2, h17a, hC17, h17b⟩
  exact scaled_general hm hu H (hZ β hβ0 hβ1).1 hmap hSm hcp hRge hRpos hr hc0 hc1

/-- Lemma 8.14: the angular log-Sobolev inequalities. -/
theorem main (ϱ : ℝ → ℝ) (hϱ : IsMollifier ϱ) :
    ∃ D : ℝ, 0 < D ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ u : Point d, ‖u‖ = 1 → ∀ r : ℝ, 0 < r →
        (∀ β : ℝ, 0 ≤ β → β ≤ 1 →
          SatisfiesLSISphere (scaledAngLaw ϱ d t β r u) (c * d / (r ^ 2 * resistance d u t))) ∧
        SatisfiesLSISphere (scaledAngLaw ϱ d t 0 r u) (c * d / r ^ 2) := by
  obtain ⟨C2, -, h2⟩ := lemma_8_2 ϱ hϱ
  obtain ⟨D5, hD5, cm, hcm, cp, hcp, h5⟩ := lemma_8_5
  obtain ⟨χ, hχ⟩ := exists_radialCutoff
  obtain ⟨D6, hD6, h6⟩ := lemma_8_6 ϱ χ hϱ hχ
  obtain ⟨h17a, C17, hC17, h17b⟩ := lemma_8_17
  obtain ⟨n₀, hn₀⟩ := sphere_lsi
  have hCK : 0 < 4 * (536 + 162 * C17) * cp := by positivity
  refine ⟨max (max D5 D6) (max 18 ((n₀ : ℝ) + 1)),
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 18) ((le_max_left _ _).trans (le_max_right _ _)),
    min (2 / (4 * (536 + 162 * C17) * cp)) (1 / 150), lt_min (by positivity) (by norm_num),
    fun t ht d hd u hu r hr => ?_⟩
  have ht2 : (16 : ℝ) ≤ t ^ 2 := by nlinarith
  have ht4 : t ^ 4 = t ^ 2 * t ^ 2 := by ring
  have ht41 : (1 : ℝ) ≤ t ^ 4 := by nlinarith
  have ht42 : t ^ 2 ≤ t ^ 4 := by nlinarith
  have hD5' : D5 * t ^ 4 ≤ (d : ℝ) :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)).trans
      hd
  have hD6' : D6 * t ^ 4 ≤ (d : ℝ) :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)).trans
      hd
  have h18 : (18 : ℝ) * t ^ 4 ≤ (d : ℝ) :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)).trans
      hd
  have hn : ((n₀ : ℝ) + 1) * t ^ 4 ≤ (d : ℝ) :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)).trans
      hd
  have hd18 : 18 * t ^ 2 ≤ (d : ℝ) := by linarith
  have hdn : n₀ + 1 ≤ d := by
    have h1 : ((n₀ : ℝ) + 1) * 1 ≤ ((n₀ : ℝ) + 1) * t ^ 4 :=
      mul_le_mul_of_nonneg_left ht41 (by positivity)
    have h2 : ((n₀ + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h2
  obtain ⟨hcd, heven, hrange, -, -, -, hnear, -, -⟩ := h2 t ht
  obtain ⟨hmap, hq_up, hq_lo, ⟨hcapLo, hcapHi⟩, -⟩ := h5 t ht d hD5' u hu
  exact main_step ht hu hcd.continuous heven hrange hnear hmap hq_up hq_lo hcapLo hcapHi
    (h6 t ht d hD6').1 h17a hC17 h17b hn₀ hd18 hdn hcm hcp
    (lt_min (by positivity) (by norm_num)) (min_le_left _ _) (min_le_right _ _) hr

end Main

end SampQueryLB.LSISampling.AngularLSI

open SampQueryLB.LSISampling SampQueryLB.LSISampling.AngularLSI

theorem solution (ϱ : ℝ → ℝ) (hϱ : IsMollifier ϱ) :
    ∃ D : ℝ, 0 < D ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ u : Point d, ‖u‖ = 1 → ∀ r : ℝ, 0 < r →
        (∀ β : ℝ, 0 ≤ β → β ≤ 1 →
          SatisfiesLSISphere (scaledAngLaw ϱ d t β r u) (c * d / (r ^ 2 * resistance d u t))) ∧
        SatisfiesLSISphere (scaledAngLaw ϱ d t 0 r u) (c * d / r ^ 2) :=
  SampQueryLB.LSISampling.AngularLSI.main ϱ hϱ
