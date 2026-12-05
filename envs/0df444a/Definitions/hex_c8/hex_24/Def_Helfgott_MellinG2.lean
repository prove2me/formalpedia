-- Prove2me | Definitions.hex_c8.hex_24.Def_Helfgott_MellinG2
-- name    : Helfgott_MellinG2
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-05T13:14:05.806578+00:00
-- url     : https://prove2.me/theorems/c8248d56-ad96-53dc-8eb8-893022487054
-- title:
--   Mellin core MellinG2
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

/- ===== TernaryGoldbach/Explicit/MellinPlancherel.lean ===== -/

/-!
# Mellin–Plancherel on `ℜs = 1/2` for `G_δ`

`∫ |G_δ(1/2 + it)|² dt = 2π ∫₀^∞ |η(u)|² du` (`η(u) = u² e^{−u²/2}`): `mellin_eq_fourier` writes
`G_δ(1/2 + it) = 𝓕F(t/2π)` with `F(u) = e^{−u/2} fδ(e^{−u})`, and Plancherel (`PlancherelReal`).
-/

open Complex MeasureTheory Set Filter FourierTransform
open scoped Real

namespace TernaryGoldbach.Explicit

/-- `F_δ(u) = e^{−u/2} fδ(e^{−u})`. -/
noncomputable def Fhalf (δ u : ℝ) : ℂ := Real.exp (-(1 / 2) * u) • fδ δ (Real.exp (-u))

theorem norm_Fhalf (δ u : ℝ) :
    ‖Fhalf δ u‖ = Real.exp (-(5 / 2) * u) * Real.exp (-(Real.exp (-u)) ^ 2 / 2) := by
  rw [Fhalf, norm_smul, norm_fδ, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have e2 : Real.exp (-u) ^ 2 = Real.exp (-(2 * u)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e2, ← mul_assoc]
  congr 1
  rw [← Real.exp_add]; congr 1; ring

theorem exp_three_halves_le : Real.exp (3 / 2) ≤ 6 := by
  have h1 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have he := Real.exp_one_lt_d9
  have h2 : Real.exp (1 / 2) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2)]
  have : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith [Real.exp_pos (1 / 2)]

theorem norm_Fhalf_le (δ u : ℝ) : ‖Fhalf δ u‖ ≤ 6 * Real.exp (-|u|) := by
  rw [norm_Fhalf]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
    have h1 : Real.exp (-(5 / 2) * u) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-(Real.exp (-u)) ^ 2 / 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := sq_nonneg (Real.exp (-u)); linarith
    calc Real.exp (-(5 / 2) * u) * Real.exp (-(Real.exp (-u)) ^ 2 / 2) ≤ Real.exp (-u) * 1 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (Real.exp_pos _).le
      _ ≤ 6 * Real.exp (-u) := by linarith [Real.exp_pos (-u)]
  · rw [abs_of_nonpos hu]
    set a := -u with ha
    have ha0 : 0 ≤ a := by linarith
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * a by linarith)
    have hsq : Real.exp (-u) ^ 2 = Real.exp (2 * a) := by
      rw [← Real.exp_nat_mul]; congr 1
    rw [hsq, ← Real.exp_add]
    have hle' : (5 / 2) * a - Real.exp (2 * a) / 2 ≤ 3 / 2 - a := by nlinarith [sq_nonneg (a - 5 / 4)]
    have hle : -(5 / 2) * u + -(Real.exp (2 * a)) / 2 ≤ 3 / 2 + -a := by
      have hu' : u = -a := by rw [ha]; ring
      rw [hu']; linarith
    calc Real.exp (-(5 / 2) * u + -(Real.exp (2 * a)) / 2) ≤ Real.exp (3 / 2 + -a) :=
          Real.exp_le_exp.2 hle
      _ = Real.exp (3 / 2) * Real.exp (-a) := Real.exp_add _ _
      _ ≤ 6 * Real.exp (-a) := by gcongr; exact exp_three_halves_le

theorem continuous_Fhalf (δ : ℝ) : Continuous (Fhalf δ) := by
  unfold Fhalf; exact (by fun_prop : Continuous fun u : ℝ => Real.exp (-(1 / 2) * u)).smul
    ((continuous_fδ δ).comp (by fun_prop))

theorem integrable_Fhalf (δ : ℝ) : Integrable (Fhalf δ) :=
  ((integrable_exp_neg_abs (c := 1) one_pos).const_mul 6).mono'
    (continuous_Fhalf δ).aestronglyMeasurable
    (Eventually.of_forall fun u => by simpa using norm_Fhalf_le δ u)

theorem memLp_Fhalf (δ : ℝ) : MemLp (Fhalf δ) 2 := by
  refine (memLp_two_iff_integrable_sq_norm (continuous_Fhalf δ).aestronglyMeasurable).2 ?_
  refine ((integrable_exp_neg_abs (c := 2) two_pos).const_mul 36).mono'
    ((continuous_Fhalf δ).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := norm_Fhalf_le δ u
  have h0 := norm_nonneg (Fhalf δ u)
  have : (6 * Real.exp (-|u|)) ^ 2 = 36 * Real.exp (-(2 * |u|)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; norm_num
  nlinarith [pow_le_pow_left₀ h0 h 2]

theorem G_half_eq_fourier (δ t : ℝ) :
    Gr (((1 / 2 : ℝ) : ℂ) + t * I) δ 0 = 𝓕 (Fhalf δ) (t / (2 * π)) := by
  rw [← mellin_fδ, mellin_eq_fourier]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero,
    add_im, mul_im, zero_add]
  congr 1

/-- **Mellin–Plancherel**: `∫ |G_δ(1/2 + it)|² dt = 2π ∫₀^∞ (u² e^{−u²/2})² du`. -/
theorem integral_norm_sq_G_half (δ : ℝ) :
    ∫ t : ℝ, ‖Gr (((1 / 2 : ℝ) : ℂ) + t * I) δ 0‖ ^ 2 =
      2 * π * ∫ u in Ioi (0:ℝ), (u ^ 2 * Real.exp (-u ^ 2 / 2)) ^ 2 := by
  simp_rw [G_half_eq_fourier]
  have h1 := Measure.integral_comp_div (fun ξ : ℝ => ‖𝓕 (Fhalf δ) ξ‖ ^ 2) (2 * π)
  rw [h1, abs_of_pos (by positivity), smul_eq_mul,
    TernaryGoldbach.integral_norm_sq_fourier (integrable_Fhalf δ) (memLp_Fhalf δ)]
  congr 1
  -- `∫ e^{−u} |fδ(e^{−u})|² du = ∫₀^∞ |fδ|²` via `mellin_eq_fourier` at `s = 1`
  set g : ℝ → ℂ := fun v => (((v ^ 2 * Real.exp (-v ^ 2 / 2)) ^ 2 : ℝ) : ℂ) with hg
  have hm := mellin_eq_fourier g (s := (1 : ℂ))
  simp only [Complex.one_re, Complex.one_im, zero_div] at hm
  rw [Real.fourier_eq] at hm
  simp only [inner_zero_right, neg_zero, Real.fourierChar_apply, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, Circle.smul_def] at hm
  simp only [one_smul] at hm
  rw [mellin] at hm
  have hL : ∫ t in Ioi (0:ℝ), (t : ℂ) ^ ((1:ℂ) - 1) • g t =
      ((∫ u in Ioi (0:ℝ), (u ^ 2 * Real.exp (-u ^ 2 / 2)) ^ 2 : ℝ) : ℂ) := by
    simp only [sub_self, Complex.cpow_zero, one_smul, hg]; exact integral_ofReal
  have hpt : ∀ v : ℝ, Real.exp (-1 * v) • g (Real.exp (-v)) = ((‖Fhalf δ v‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    rw [Complex.real_smul, hg, ← Complex.ofReal_mul]
    congr 1
    rw [norm_Fhalf]
    have h5 : Real.exp (-(5 / 2) * v) ^ 2 = Real.exp (-v) ^ 5 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h1 : Real.exp (-1 * v) = Real.exp (-v) := by ring_nf
    rw [h1, mul_pow (Real.exp (-(5 / 2) * v)), h5]
    ring
  have hR : ∫ v, Real.exp (-1 * v) • g (Real.exp (-v)) = ((∫ x, ‖Fhalf δ x‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hpt]; exact integral_ofReal
  rw [hL, hR] at hm
  exact_mod_cast hm.symm

/-! ## Changes of variable, and Plancherel for the derivative -/

/-- `∫ e^{−u} g(e^{−u}) du = ∫₀^∞ g` (`mellin_eq_fourier` at `s = 1`). -/
theorem integral_exp_neg_comp (g : ℝ → ℝ) :
    ∫ u : ℝ, Real.exp (-u) * g (Real.exp (-u)) = ∫ v in Ioi (0:ℝ), g v := by
  have hm := mellin_eq_fourier (fun v => (g v : ℂ)) (s := (1 : ℂ))
  simp only [Complex.one_re, Complex.one_im, zero_div] at hm
  rw [Real.fourier_eq] at hm
  simp only [inner_zero_right, neg_zero, Real.fourierChar_apply, mul_zero, Complex.ofReal_zero,
    zero_mul, Complex.exp_zero, Circle.smul_def] at hm
  simp only [one_smul] at hm
  rw [mellin] at hm
  have hL : ∫ t in Ioi (0:ℝ), (t : ℂ) ^ ((1:ℂ) - 1) • ((g t : ℝ) : ℂ) = ((∫ v in Ioi (0:ℝ), g v : ℝ) : ℂ) := by
    simp only [sub_self, Complex.cpow_zero, one_smul]; exact integral_ofReal
  have hR : ∫ v : ℝ, Real.exp (-1 * v) • ((g (Real.exp (-v)) : ℝ) : ℂ) =
      ((∫ u : ℝ, Real.exp (-u) * g (Real.exp (-u)) : ℝ) : ℂ) := by
    have e : ∀ v : ℝ, Real.exp (-1 * v) • ((g (Real.exp (-v)) : ℝ) : ℂ) =
        ((Real.exp (-v) * g (Real.exp (-v)) : ℝ) : ℂ) := by
      intro v; rw [Complex.real_smul, ← Complex.ofReal_mul, neg_one_mul]
    simp_rw [e]; exact integral_ofReal
  rw [hL, hR] at hm
  exact_mod_cast hm.symm

/-- `η(v)² = (v² e^{−v²/2})²`. -/
noncomputable def etaSq (v : ℝ) : ℝ := (v ^ 2 * Real.exp (-v ^ 2 / 2)) ^ 2

theorem norm_Fhalf_sq (δ u : ℝ) : ‖Fhalf δ u‖ ^ 2 = Real.exp (-u) * etaSq (Real.exp (-u)) := by
  rw [norm_Fhalf, etaSq]
  have h5 : Real.exp (-(5 / 2) * u) ^ 2 = Real.exp (-u) ^ 5 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [mul_pow (Real.exp (-(5 / 2) * u)), h5]
  ring

theorem integral_norm_sq_Fhalf (δ : ℝ) : ∫ u, ‖Fhalf δ u‖ ^ 2 = ∫ v in Ioi (0:ℝ), etaSq v := by
  simp_rw [norm_Fhalf_sq]; exact integral_exp_neg_comp etaSq

theorem integral_sq_mul_norm_sq_Fhalf (δ : ℝ) :
    ∫ u, u ^ 2 * ‖Fhalf δ u‖ ^ 2 = ∫ v in Ioi (0:ℝ), Real.log v ^ 2 * etaSq v := by
  rw [← integral_exp_neg_comp (fun v => Real.log v ^ 2 * etaSq v)]
  congr 1; ext u
  rw [norm_Fhalf_sq, Real.log_exp]; ring

/-- Continuous functions with `‖g x‖ ≤ C e^{−c|x|}` are in `L¹ ∩ L²`. -/
theorem integrable_memLp_of_exp {g : ℝ → ℂ} (hg : Continuous g) {C c : ℝ} (hc : 0 < c)
    (hb : ∀ x, ‖g x‖ ≤ C * Real.exp (-(c * |x|))) : Integrable g ∧ MemLp g 2 := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg (g 0)).trans (hb 0); simp at this; exact this
  refine ⟨((integrable_exp_neg_abs hc).const_mul C).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using hb x), ?_⟩
  refine (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2 ?_
  refine ((integrable_exp_neg_abs (c := 2 * c) (by linarith)).const_mul (C ^ 2)).mono'
    (hg.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h := hb x
  have h0 := norm_nonneg (g x)
  have : (C * Real.exp (-(c * |x|))) ^ 2 = C ^ 2 * Real.exp (-(2 * c * |x|)) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  nlinarith [pow_le_pow_left₀ h0 h 2]

theorem norm_smul_Fhalf_le (δ x : ℝ) : ‖x • Fhalf δ x‖ ≤ 12 * Real.exp (-((1 / 2) * |x|)) := by
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := norm_Fhalf_le δ x
  have h2 : |x| ≤ 2 * Real.exp ((1 / 2) * |x|) := by
    have := Real.add_one_le_exp ((1 / 2) * |x|); linarith
  have h3 : Real.exp ((1 / 2) * |x|) * Real.exp (-|x|) = Real.exp (-((1 / 2) * |x|)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |x| * ‖Fhalf δ x‖ ≤ (2 * Real.exp ((1 / 2) * |x|)) * (6 * Real.exp (-|x|)) :=
        mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = 12 * (Real.exp ((1 / 2) * |x|) * Real.exp (-|x|)) := by ring
    _ = _ := by rw [h3]

theorem integrable_smul_Fhalf (δ : ℝ) : Integrable fun x : ℝ => x • Fhalf δ x :=
  (integrable_memLp_of_exp (continuous_id.smul (continuous_Fhalf δ)) (by norm_num)
    (norm_smul_Fhalf_le δ)).1

/-- `f(t) = G_δ(1/2 + it)`. -/
noncomputable def fline (δ t : ℝ) : ℂ := Gr (((1 / 2 : ℝ) : ℂ) + t * I) δ 0

/-- The integrand of `f'`. -/
noncomputable def FhalfD (δ x : ℝ) : ℂ := (-2 * π * I * x) • Fhalf δ x

/-- `f'(t)`. -/
noncomputable def flineD (δ t : ℝ) : ℂ := (1 / (2 * π) : ℝ) • 𝓕 (FhalfD δ) (t / (2 * π))

theorem norm_FhalfD_le (δ x : ℝ) : ‖FhalfD δ x‖ ≤ 2 * π * 12 * Real.exp (-((1 / 2) * |x|)) := by
  have e : FhalfD δ x = (-2 * π * I) * (x • Fhalf δ x) := by
    rw [FhalfD, smul_eq_mul, Complex.real_smul]; ring
  rw [e, norm_mul]
  have : ‖-2 * π * I‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [this, mul_assoc (2 * π)]
  exact mul_le_mul_of_nonneg_left (norm_smul_Fhalf_le δ x) (by positivity)

theorem continuous_FhalfD (δ : ℝ) : Continuous (FhalfD δ) := by
  have := continuous_Fhalf δ
  unfold FhalfD
  fun_prop

theorem integrable_memLp_FhalfD (δ : ℝ) : Integrable (FhalfD δ) ∧ MemLp (FhalfD δ) 2 :=
  integrable_memLp_of_exp (continuous_FhalfD δ) (by norm_num) (norm_FhalfD_le δ)

theorem fline_eq (δ t : ℝ) : fline δ t = 𝓕 (Fhalf δ) (t / (2 * π)) := G_half_eq_fourier δ t

theorem hasDerivAt_fline (δ t : ℝ) : HasDerivAt (fline δ) (flineD δ t) t := by
  have h := Real.hasDerivAt_fourier (integrable_Fhalf δ) (integrable_smul_Fhalf δ) (t / (2 * π))
  have h2 : HasDerivAt (fun t : ℝ => t / (2 * π)) (1 / (2 * π)) t := by
    simpa using (hasDerivAt_id t).div_const (2 * π)
  have h3 := h.scomp t h2
  have e : fline δ = 𝓕 (Fhalf δ) ∘ fun t : ℝ => t / (2 * π) := funext fun t => fline_eq δ t
  rw [e]
  exact h3

theorem continuous_fline (δ : ℝ) : Continuous (fline δ) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_fline δ t).continuousAt

theorem continuous_flineD (δ : ℝ) : Continuous (flineD δ) := by
  have hc : Continuous (𝓕 (FhalfD δ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop)
      (integrable_memLp_FhalfD δ).1
  have h2 : Continuous fun t : ℝ => t / (2 * π) := by fun_prop
  unfold flineD
  exact (hc.comp h2).const_smul (1 / (2 * π) : ℝ)

theorem integral_norm_sq_fline (δ : ℝ) :
    ∫ t, ‖fline δ t‖ ^ 2 = 2 * π * ∫ v in Ioi (0:ℝ), etaSq v := by
  have := integral_norm_sq_G_half δ
  simp only [fline]
  rw [this]; rfl

theorem integral_norm_sq_flineD (δ : ℝ) :
    ∫ t, ‖flineD δ t‖ ^ 2 = 2 * π * ∫ v in Ioi (0:ℝ), Real.log v ^ 2 * etaSq v := by
  have hpi : 0 < 2 * π := by positivity
  have e1 : ∀ t, ‖flineD δ t‖ ^ 2 = (1 / (2 * π)) ^ 2 * ‖𝓕 (FhalfD δ) (t / (2 * π))‖ ^ 2 := by
    intro t
    rw [flineD, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity)]
  simp_rw [e1]
  rw [integral_const_mul]
  have h1 := Measure.integral_comp_div (fun ξ : ℝ => ‖𝓕 (FhalfD δ) ξ‖ ^ 2) (2 * π)
  rw [h1, abs_of_pos hpi, smul_eq_mul, TernaryGoldbach.integral_norm_sq_fourier
    (integrable_memLp_FhalfD δ).1 (integrable_memLp_FhalfD δ).2]
  have e2 : ∀ x, ‖FhalfD δ x‖ ^ 2 = (2 * π) ^ 2 * (x ^ 2 * ‖Fhalf δ x‖ ^ 2) := by
    intro x
    have e : FhalfD δ x = (-2 * π * I) * (x • Fhalf δ x) := by
      rw [FhalfD, smul_eq_mul, Complex.real_smul]; ring
    rw [e, norm_mul, norm_smul, Real.norm_eq_abs]
    have : ‖-2 * π * I‖ = 2 * π := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [this, mul_pow, mul_pow (|x|), sq_abs]
  simp_rw [e2]
  rw [integral_const_mul, integral_sq_mul_norm_sq_Fhalf]
  field_simp

/-! ## The two constants -/

theorem integral_rpow_exp_sq {q : ℝ} (hq : -1 < q) :
    ∫ v in Ioi (0:ℝ), v ^ q * Real.exp (-v ^ (2:ℝ)) = (1 / 2) * Real.Gamma ((q + 1) / 2) :=
  integral_rpow_mul_exp_neg_rpow (by norm_num) hq

theorem Gamma_five_halves : Real.Gamma (5 / 2) = 3 / 4 * √π := by
  have h1 : Real.Gamma (3 / 2) = 1 / 2 * √π := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), h1]; ring

theorem etaSq_eq {v : ℝ} (_hv : 0 < v) : etaSq v = v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ)) := by
  have h1 : (v ^ 2) ^ 2 = v ^ 4 := by ring
  have h2 : Real.exp (-v ^ 2 / 2) ^ 2 = Real.exp (-v ^ 2) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [etaSq, mul_pow, h1, h2, Real.rpow_two, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]

/-- `∫₀^∞ η² = 3√π/8`. -/
theorem integral_etaSq : ∫ v in Ioi (0:ℝ), etaSq v = 3 * √π / 8 := by
  rw [setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => etaSq_eq hv,
    integral_rpow_exp_sq (by norm_num)]
  norm_num [Gamma_five_halves]; ring

theorem log_sq_le (v : ℝ) (hv : 0 < v) : Real.log v ^ 2 ≤ v + v⁻¹ - 2 := by
  set t := Real.log v with ht
  have hv' : v = Real.exp t := (Real.exp_log hv).symm
  have hvi : v⁻¹ = Real.exp (-t) := by rw [hv', Real.exp_neg]
  have hs : Real.exp t + Real.exp (-t) - 2 = 4 * Real.sinh (t / 2) ^ 2 := by
    rw [Real.sinh_eq]
    have h1 : Real.exp t = Real.exp (t / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : Real.exp (-t) = Real.exp (-(t / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; ring
    have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
    rw [h1, h2]; nlinarith [h3]
  have hsq : (t / 2) ^ 2 ≤ Real.sinh (t / 2) ^ 2 := by
    rcases le_total 0 t with h | h
    · have := Real.self_le_sinh_iff.2 (by linarith : 0 ≤ t / 2)
      exact pow_le_pow_left₀ (by linarith) this 2
    · have := Real.sinh_le_self_iff.2 (by linarith : t / 2 ≤ 0)
      nlinarith
  rw [hvi]; nth_rewrite 1 [hv']
  nlinarith

/-- `∫₀^∞ (log v)² η(v)² dv ≤ 3/2 − 3√π/4`. -/
theorem integral_log_sq_etaSq_le :
    ∫ v in Ioi (0:ℝ), Real.log v ^ 2 * etaSq v ≤ 3 / 2 - 3 * √π / 4 := by
  have i5 := integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := 5) (by norm_num) (by norm_num)
  have i3 := integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := 3) (by norm_num) (by norm_num)
  have i4 := integrableOn_rpow_mul_exp_neg_rpow (p := 2) (s := 4) (by norm_num) (by norm_num)
  set R : ℝ → ℝ := fun v => v ^ (5:ℝ) * Real.exp (-v ^ (2:ℝ)) + v ^ (3:ℝ) * Real.exp (-v ^ (2:ℝ)) -
    2 * (v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ))) with hR
  have iR : IntegrableOn R (Ioi 0) := (i5.add i3).sub (i4.const_mul 2)
  have hpt : ∀ v ∈ Ioi (0:ℝ), Real.log v ^ 2 * etaSq v ≤ R v := by
    intro v (hv : 0 < v)
    rw [etaSq_eq hv]
    have h := log_sq_le v hv
    have e : R v = (v + v⁻¹ - 2) * (v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ))) := by
      simp only [hR]
      have h5 : v ^ (5:ℝ) = v * v ^ (4:ℝ) := by
        rw [show (5:ℝ) = 1 + 4 by norm_num, Real.rpow_add hv, Real.rpow_one]
      have h3 : v ^ (3:ℝ) = v⁻¹ * v ^ (4:ℝ) := by
        rw [show (4:ℝ) = 1 + 3 by norm_num, Real.rpow_add hv, Real.rpow_one, ← mul_assoc,
          inv_mul_cancel₀ hv.ne', one_mul]
      rw [h5, h3]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have iL : IntegrableOn (fun v => Real.log v ^ 2 * etaSq v) (Ioi 0) := by
    refine iR.mono' (by unfold etaSq; fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v hv => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold etaSq; positivity)]
    exact hpt v hv
  refine (setIntegral_mono_on iL iR measurableSet_Ioi hpt).trans (le_of_eq ?_)
  have hs : ∫ v in Ioi (0:ℝ), R v = (∫ v in Ioi (0:ℝ), v ^ (5:ℝ) * Real.exp (-v ^ (2:ℝ))) +
      (∫ v in Ioi (0:ℝ), v ^ (3:ℝ) * Real.exp (-v ^ (2:ℝ))) -
        2 * ∫ v in Ioi (0:ℝ), v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ)) := by
    have j1 : IntegrableOn (fun v : ℝ => v ^ (5:ℝ) * Real.exp (-v ^ (2:ℝ)) +
        v ^ (3:ℝ) * Real.exp (-v ^ (2:ℝ))) (Ioi 0) := i5.add i3
    have j2 : IntegrableOn (fun v : ℝ => 2 * (v ^ (4:ℝ) * Real.exp (-v ^ (2:ℝ)))) (Ioi 0) :=
      i4.const_mul 2
    rw [← integral_add i5 i3, ← integral_const_mul, ← integral_sub j1 j2]
  rw [hs, integral_rpow_exp_sq (by norm_num), integral_rpow_exp_sq (by norm_num),
    integral_rpow_exp_sq (by norm_num)]
  have g3 : Real.Gamma 3 = 2 := by
    rw [show (3:ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_two]; norm_num
  rw [show ((5:ℝ) + 1) / 2 = 3 by norm_num, show ((3:ℝ) + 1) / 2 = 2 by norm_num,
    show ((4:ℝ) + 1) / 2 = 5 / 2 by norm_num, g3, Real.Gamma_two, Gamma_five_halves]
  ring

theorem sqrt_pi_bounds : 1.77245 ≤ √π ∧ √π ≤ 1.77246 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; have := Real.pi_gt_d6; nlinarith
  · rw [Real.sqrt_le_left (by norm_num)]; have := Real.pi_lt_d6; nlinarith

end TernaryGoldbach.Explicit


/- ===== TernaryGoldbach/Explicit/LineZeros.lean ===== -/

/-!
# Sums of `|G_δ(ρ)|` over zeros on the critical line

`|f(γ)| ≤ (1/h)∫_I |f| + ∫_I |f'|` on a window `I ∋ γ` of length `h`; summing over windows of zeros
(each of total multiplicity `≤ Z`) and Cauchy–Schwarz with the Plancherel identities
(`MellinPlancherel`) gives `Σ m_ρ |G(ρ)| ≤ Z √(2Jh) (√(2π·0.6647)/h + √(2π·0.1707))`.
-/

open Complex MeasureTheory Set Filter
open scoped Real

namespace TernaryGoldbach.Explicit

/-- **Sobolev on an interval**. -/
theorem norm_le_sobolev {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    {a b γ : ℝ} (hab : a < b) (hγ : γ ∈ Icc a b) :
    ‖f γ‖ ≤ (1 / (b - a)) * (∫ t in a..b, ‖f t‖) + ∫ t in a..b, ‖f' t‖ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  set M := ∫ t in a..b, ‖f' t‖ with hM
  have hmono : ∀ c d : ℝ, a ≤ c → c ≤ d → d ≤ b → ∫ u in c..d, ‖f' u‖ ≤ M := fun c d hc hcd hd =>
    intervalIntegral.integral_mono_interval hc hcd hd
      (Eventually.of_forall fun u => norm_nonneg _) (hf'.norm.intervalIntegrable _ _)
  have hpt : ∀ t ∈ Icc a b, ‖f γ‖ ≤ ‖f t‖ + M := by
    intro t ht
    have hftc : ∫ u in t..γ, f' u = f γ - f t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf u) (hf'.intervalIntegrable _ _)
    have h1 : ‖∫ u in t..γ, f' u‖ ≤ M := by
      rcases le_total t γ with h | h
      · exact (intervalIntegral.norm_integral_le_integral_norm h).trans (hmono t γ ht.1 h hγ.2)
      · rw [intervalIntegral.integral_symm, norm_neg]
        exact (intervalIntegral.norm_integral_le_integral_norm h).trans (hmono γ t hγ.1 h ht.2)
    rw [hftc] at h1
    calc ‖f γ‖ = ‖f t + (f γ - f t)‖ := by ring_nf
      _ ≤ ‖f t‖ + ‖f γ - f t‖ := norm_add_le _ _
      _ ≤ ‖f t‖ + M := by linarith
  have hint : ∫ _ in a..b, ‖f γ‖ ≤ ∫ t in a..b, (‖f t‖ + M) :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      ((hfc.norm.add continuous_const).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add (hfc.norm.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hint
  have hba : 0 < b - a := by linarith
  rw [one_div, ← div_eq_inv_mul, div_add' _ _ _ hba.ne', le_div_iff₀ hba]
  nlinarith

/-- **Cauchy–Schwarz on an interval** (via AM–GM): `∫_a^b |g| ≤ √(A(b − a))` if `∫ |g|² ≤ A`. -/
theorem intervalIntegral_norm_le_sqrt {g : ℝ → ℂ} (hg : Continuous g)
    (hg2 : Integrable fun t => ‖g t‖ ^ 2) {A : ℝ} (hA : 0 < A) (hgA : ∫ t, ‖g t‖ ^ 2 ≤ A)
    {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, ‖g t‖ ≤ √(A * (b - a)) := by
  set L := b - a with hL
  have hL0 : 0 < L := by rw [hL]; linarith
  set s := √(A * L) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s ^ 2 = A * L := Real.sq_sqrt (by positivity)
  set c := s / L with hc
  have hc0 : 0 < c := by positivity
  have hpt : ∀ t, ‖g t‖ ≤ ‖g t‖ ^ 2 / (2 * c) + c / 2 := by
    intro t
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖g t‖ - c)]
  have hgc := hg
  have i1 : IntervalIntegrable (fun t => ‖g t‖ ^ 2 / (2 * c)) volume a b :=
    (by fun_prop : Continuous fun t => ‖g t‖ ^ 2 / (2 * c)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => ‖g t‖ ^ 2 / (2 * c) + c / 2) volume a b :=
    (by fun_prop : Continuous fun t => ‖g t‖ ^ 2 / (2 * c) + c / 2).intervalIntegrable _ _
  have h1 : ∫ t in a..b, ‖g t‖ ≤ ∫ t in a..b, (‖g t‖ ^ 2 / (2 * c) + c / 2) :=
    intervalIntegral.integral_mono_on hab.le (hg.norm.intervalIntegrable _ _) i2 fun t _ => hpt t
  have h2 : ∫ t in a..b, ‖g t‖ ^ 2 ≤ A := by
    rw [intervalIntegral.integral_of_le hab.le]
    exact (setIntegral_le_integral hg2 (Eventually.of_forall fun t => by positivity)).trans hgA
  rw [intervalIntegral.integral_add i1 intervalIntegrable_const, intervalIntegral.integral_div, intervalIntegral.integral_const,
    smul_eq_mul] at h1
  have h3 : (∫ t in a..b, ‖g t‖ ^ 2) / (2 * c) ≤ A / (2 * c) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have h4 : A / (2 * c) + (b - a) * (c / 2) = s := by
    rw [← hL, hc]; field_simp; nlinarith [hs2]
  linarith

/-- **Window sums**: if each window `[(k − J)h, (k − J + 1)h]` carries total weight `≤ Z`, then
`Σ m_u |f(ℑu)| ≤ Z ((1/h)∫_{−Jh}^{Jh}|f| + ∫_{−Jh}^{Jh}|f'|)`. -/
theorem sum_window_le {S : Finset ℂ} (m : ℂ → ℝ) (hm : ∀ u ∈ S, 0 ≤ m u) {h T0 Z : ℝ} (hh : 0 < h)
    (J : ℕ) (hJ : T0 < J * h) (hS : ∀ u ∈ S, |u.im| ≤ T0) (_hZ0 : 0 ≤ Z)
    (hZ : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => (⌊u.im / h⌋ + J).toNat = k), m u ≤ Z)
    {f f' : ℝ → ℂ} (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    ∑ u ∈ S, m u * ‖f u.im‖ ≤
      Z * ((1 / h) * (∫ t in (-(J * h))..(J * h), ‖f t‖) + ∫ t in (-(J * h))..(J * h), ‖f' t‖) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hf t).continuousAt
  set idx : ℂ → ℕ := fun u => (⌊u.im / h⌋ + J).toNat with hidx
  set a : ℕ → ℝ := fun k => ((k : ℝ) - J) * h with ha
  set W : ℕ → ℝ := fun k => (1 / h) * (∫ t in a k..a (k + 1), ‖f t‖) + ∫ t in a k..a (k + 1), ‖f' t‖
    with hW
  have hW0 : ∀ k, 0 ≤ W k := by
    intro k
    have hak : a k ≤ a (k + 1) := by simp only [ha]; push_cast; nlinarith
    have i1 := intervalIntegral.integral_nonneg (μ := volume) hak fun t _ => norm_nonneg (f t)
    have i2 := intervalIntegral.integral_nonneg (μ := volume) hak fun t _ => norm_nonneg (f' t)
    simp only [hW]; positivity
  -- each zero lies in its window
  have hwin : ∀ u ∈ S, idx u < 2 * J ∧ u.im ∈ Icc (a (idx u)) (a (idx u + 1)) := by
    intro u hu
    have hb := abs_le.1 (hS u hu)
    have hT0h : T0 / h < J := by rw [div_lt_iff₀ hh]; exact hJ
    have hl : -(J : ℝ) < u.im / h := by
      rw [lt_div_iff₀ hh]; linarith
    have hr : u.im / h < J := lt_of_le_of_lt (div_le_div_of_nonneg_right hb.2 hh.le) hT0h
    have hfl1 : -(J : ℤ) ≤ ⌊u.im / h⌋ := by
      rw [Int.le_floor]; push_cast; linarith
    have hfl2 : ⌊u.im / h⌋ < J := by
      rw [Int.floor_lt]; push_cast; exact hr
    have hnn : 0 ≤ ⌊u.im / h⌋ + J := by linarith
    have hk : ((idx u : ℕ) : ℤ) = ⌊u.im / h⌋ + J := Int.toNat_of_nonneg hnn
    have hkR : ((idx u : ℕ) : ℝ) = (⌊u.im / h⌋ : ℝ) + J := by exact_mod_cast hk
    refine ⟨by omega, ?_, ?_⟩
    · simp only [ha]; rw [hkR]
      have := Int.floor_le (u.im / h)
      have : (⌊u.im / h⌋ : ℝ) * h ≤ u.im := by rwa [le_div_iff₀ hh] at this
      nlinarith
    · simp only [ha]; push_cast; rw [hkR]
      have := Int.lt_floor_add_one (u.im / h)
      have : u.im < ((⌊u.im / h⌋ : ℝ) + 1) * h := by rwa [div_lt_iff₀ hh] at this
      nlinarith
  have hpt : ∀ u ∈ S, ‖f u.im‖ ≤ W (idx u) := by
    intro u hu
    have h1 := norm_le_sobolev hf hf' (a := a (idx u)) (b := a (idx u + 1))
      (by simp only [ha]; push_cast; nlinarith) (hwin u hu).2
    have e : a (idx u + 1) - a (idx u) = h := by simp only [ha]; push_cast; ring
    rw [e] at h1
    exact h1
  calc ∑ u ∈ S, m u * ‖f u.im‖ ≤ ∑ u ∈ S, m u * W (idx u) :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hpt u hu) (hm u hu)
    _ = ∑ k ∈ Finset.range (2 * J), ∑ u ∈ S.filter (fun u => idx u = k), m u * W (idx u) :=
        (Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_range.2 (hwin u hu).1) _).symm
    _ = ∑ k ∈ Finset.range (2 * J), W k * ∑ u ∈ S.filter (fun u => idx u = k), m u := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.1 hu).2]; ring
    _ ≤ ∑ k ∈ Finset.range (2 * J), W k * Z :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hZ k) (hW0 k)
    _ = Z * ∑ k ∈ Finset.range (2 * J), W k := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
        congr 1
        simp only [hW]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hfc.norm.intervalIntegrable _ _),
          intervalIntegral.sum_integral_adjacent_intervals (fun k _ => hf'.norm.intervalIntegrable _ _)]
        simp only [ha]; push_cast
        congr 3 <;> ring

theorem integrable_norm_sq_fline (δ : ℝ) : Integrable fun t => ‖fline δ t‖ ^ 2 := by
  have hM := TernaryGoldbach.memLp_fourier (integrable_Fhalf δ) (memLp_Fhalf δ)
  have h := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).1 hM
  have h2 := h.comp_div (show (2 * π : ℝ) ≠ 0 by positivity)
  refine h2.congr (Eventually.of_forall fun t => ?_)
  simp only [fline_eq]

theorem integrable_norm_sq_flineD (δ : ℝ) : Integrable fun t => ‖flineD δ t‖ ^ 2 := by
  have hM := TernaryGoldbach.memLp_fourier (integrable_memLp_FhalfD δ).1 (integrable_memLp_FhalfD δ).2
  have h := (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).1 hM
  have h2 := (h.comp_div (show (2 * π : ℝ) ≠ 0 by positivity)).const_mul ((1 / (2 * π)) ^ 2)
  refine h2.congr (Eventually.of_forall fun t => ?_)
  simp only [flineD, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * π))]

theorem integral_norm_sq_fline_le (δ : ℝ) : ∫ t, ‖fline δ t‖ ^ 2 ≤ 2 * π * 0.6647 := by
  rw [integral_norm_sq_fline, integral_etaSq]
  have := sqrt_pi_bounds.2
  have hpi := Real.pi_pos
  nlinarith

theorem integral_norm_sq_flineD_le (δ : ℝ) : ∫ t, ‖flineD δ t‖ ^ 2 ≤ 2 * π * 0.1707 := by
  rw [integral_norm_sq_flineD]
  have := integral_log_sq_etaSq_le
  have := sqrt_pi_bounds.1
  have hpi := Real.pi_pos
  nlinarith

/-- **Zeros on the critical line**: under the window hypothesis, with `T₀ < Jh`,
`Σ m_u |G_δ(1/2 + iℑu)| ≤ Z ((1/h)√(2π·0.6647·2Jh) + √(2π·0.1707·2Jh))`. -/
theorem sum_window_fline_le {S : Finset ℂ} (m : ℂ → ℝ) (hm : ∀ u ∈ S, 0 ≤ m u) {h T0 Z : ℝ}
    (hh : 0 < h) (hT0 : 0 ≤ T0) (J : ℕ) (hJ : T0 < J * h) (hS : ∀ u ∈ S, |u.im| ≤ T0) (hZ0 : 0 ≤ Z)
    (hZ : ∀ k : ℕ, ∑ u ∈ S.filter (fun u => (⌊u.im / h⌋ + J).toNat = k), m u ≤ Z) (δ : ℝ) :
    ∑ u ∈ S, m u * ‖fline δ u.im‖ ≤
      Z * ((1 / h) * √(2 * π * 0.6647 * (2 * (J * h))) + √(2 * π * 0.1707 * (2 * (J * h)))) := by
  have hJh : 0 < (J : ℝ) * h := by linarith
  refine (sum_window_le m hm hh J hJ hS hZ0 hZ (hasDerivAt_fline δ) (continuous_flineD δ)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hZ0
  have e : (J : ℝ) * h - -(J * h) = 2 * (J * h) := by ring
  have h1 := intervalIntegral_norm_le_sqrt (continuous_fline δ) (integrable_norm_sq_fline δ)
    (by positivity) (integral_norm_sq_fline_le δ) (a := -(J * h)) (b := J * h) (by linarith)
  have h2 := intervalIntegral_norm_le_sqrt (continuous_flineD δ) (integrable_norm_sq_flineD δ)
    (by positivity) (integral_norm_sq_flineD_le δ) (a := -(J * h)) (b := J * h) (by linarith)
  rw [e] at h1 h2
  have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 1 / h)
  linarith

end TernaryGoldbach.Explicit


/- ===== TernaryGoldbach/Explicit/GammaBounds.lean ===== -/

/-!
# `|Γ(x + iy)| ≤ e^{−φ|y|} Γ(x)/cos^x φ` (`x > 0`, `0 ≤ φ < π/2`)

Substituting `t = u²/2` in the Gamma integral, `G_0(2a − 2) = 2^{a−1} Γ(a)` (`G_δ` from `MellinRotate`),
so the rotation bound for `G_0` with angle `φ/2` is the rotation bound for `Γ` with angle `φ`.
-/

open Complex MeasureTheory Set
open scoped Real

namespace TernaryGoldbach.Explicit

theorem Gr_zero_zero_eq (s : ℂ) (hs : -2 < s.re) :
    Gr s 0 0 = (1 / 2 : ℂ) * (2 : ℂ) ^ ((s + 2) / 2) * Complex.Gamma ((s + 2) / 2) := by
  rw [← mellin_fδ]
  -- `fδ 0 t = t^2 • exp(−t²/2)`
  have e1 : fδ 0 = fun t : ℝ => (t : ℂ) ^ (2 : ℂ) • ((Real.exp (-(t ^ (2 : ℝ)) / 2) : ℝ) : ℂ) := by
    ext t
    simp only [fδ, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, smul_eq_mul,
      Real.rpow_two]
    push_cast
    rw [Complex.cpow_two]
  rw [e1, mellin_cpow_smul, mellin_comp_rpow (fun v : ℝ => ((Real.exp (-v / 2) : ℝ) : ℂ)) _ 2, abs_two]
  have e3 : (fun v : ℝ => ((Real.exp (-v / 2) : ℝ) : ℂ)) =
      fun v => ((Real.exp (-((1 / 2 : ℝ) * v)) : ℝ) : ℂ) := by
    ext v; congr 2; ring
  rw [e3, mellin_comp_mul_left (fun w : ℝ => ((Real.exp (-w) : ℝ) : ℂ)) _ (by norm_num),
    ← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral (by simp; linarith)]
  have h2 : ((1 / 2 : ℝ) : ℂ) ^ (-((s + 2) / ((2:ℝ) : ℂ))) = (2 : ℂ) ^ ((s + 2) / 2) := by
    rw [show ((1 / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ by push_cast; ring,
      Complex.inv_cpow _ _ (by
        have : (2:ℂ).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨by norm_num, by norm_num⟩
        rw [this]; exact Real.pi_ne_zero.symm), Complex.cpow_neg, inv_inv]
    norm_num
  simp only [smul_eq_mul, Complex.real_smul]
  rw [h2]
  push_cast
  ring

/-- **Rotation bound for `Γ`**: `|Γ(x + iy)| ≤ e^{−φ|y|} Γ(x)/cos^x φ` for `x > 0`, `0 ≤ φ < π/2`. -/
theorem norm_Gamma_le_rot {a : ℂ} (ha : 0 < a.re) {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ : φ < π / 2) :
    ‖Complex.Gamma a‖ ≤ Real.exp (-(φ * |a.im|)) * Real.Gamma a.re * (Real.cos φ) ^ (-a.re) := by
  set s := 2 * a - 2 with hs
  have hsre : s.re = 2 * a.re - 2 := by simp [hs]
  have hsim : s.im = 2 * a.im := by simp [hs]
  have hs2 : -2 < s.re := by rw [hsre]; linarith
  have hsa : (s + 2) / 2 = a := by rw [hs]; ring
  have hG := Gr_zero_zero_eq s hs2
  rw [hsa] at hG
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ⟩
  set θ : ℝ := if 0 ≤ s.im then φ / 2 else -(φ / 2) with hθ
  have habs : |θ| = φ / 2 := by rw [hθ]; split_ifs <;> simp [abs_of_nonneg (by linarith : (0:ℝ) ≤ φ / 2)]
  have hsg : 0 ≤ θ * s.im := by
    rw [hθ]; split_ifs with h
    · exact mul_nonneg (by linarith) h
    · push Not at h; nlinarith
  have hcos2 : Real.cos (2 * θ) = Real.cos φ := by
    rw [hθ]; split_ifs
    · congr 1; ring
    · rw [show 2 * -(φ / 2) = -φ by ring, Real.cos_neg]
  have hrot := norm_Gr_le s 0 (θ := θ) (by rw [habs]; linarith) hs2 hsg
  rw [habs, hcos2] at hrot
  simp only [abs_zero, mul_zero, zero_mul, add_zero] at hrot
  -- the Gaussian integral is a Gamma value
  have hint := _root_.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := s.re + 1) (b := Real.cos φ / 2)
    (by norm_num) (by linarith) (by positivity)
  have e : ∫ r in Ioi (0:ℝ), r ^ (s.re + 1) * Real.exp (-(Real.cos φ / 2) * r ^ 2) =
      ∫ r in Ioi (0:ℝ), r ^ (s.re + 1) * Real.exp (-(Real.cos φ / 2) * r ^ (2:ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    rw [Real.rpow_two]
  rw [e, hint] at hrot
  have hq : (s.re + 1 + 1) / 2 = a.re := by rw [hsre]; ring
  rw [hq, hsim, abs_mul, abs_two] at hrot
  -- `‖G_0(s)‖ = 2^{x−1} ‖Γ(a)‖`
  have h2a : ‖(2:ℂ) ^ a‖ = (2:ℝ) ^ a.re := by
    have := Complex.norm_natCast_cpow_of_pos (by norm_num : 0 < 2) a
    simpa using this
  rw [hG, norm_mul, norm_mul, h2a] at hrot
  have h2x : 0 < (2:ℝ) ^ a.re := by positivity
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hnorm] at hrot
  have hrpow : (Real.cos φ / 2) ^ (-(s.re + 1 + 1) / 2) = (Real.cos φ) ^ (-a.re) * (2:ℝ) ^ a.re := by
    rw [show -(s.re + 1 + 1) / 2 = -a.re by rw [hsre]; ring, Real.div_rpow hcos.le (by norm_num),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), div_inv_eq_mul]
  rw [hrpow] at hrot
  have hφe : φ / 2 * (2 * |a.im|) = φ * |a.im| := by ring
  rw [hφe] at hrot
  -- divide by `2^{x}/2`
  have : (1 / 2) * (2:ℝ) ^ a.re * ‖Complex.Gamma a‖ ≤
      (1 / 2) * (2:ℝ) ^ a.re * (Real.exp (-(φ * |a.im|)) * Real.Gamma a.re * (Real.cos φ) ^ (-a.re)) := by
    calc (1 / 2) * (2:ℝ) ^ a.re * ‖Complex.Gamma a‖
        ≤ Real.exp (-(φ * |a.im|)) * ((Real.cos φ) ^ (-a.re) * (2:ℝ) ^ a.re * (1 / 2) * Real.Gamma a.re) :=
          hrot
      _ = _ := by ring
  exact le_of_mul_le_mul_left this (by positivity)

end TernaryGoldbach.Explicit


/- ===== TernaryGoldbach/Explicit/LGrowthPoly.lean ===== -/

/-!
# Polynomial growth of `L(s, χ)` on `−8 ≤ ℜs ≤ 1/4`

`L(1 − s, χ) = q^{s−1/2} ε Γℝ(s+κ) L(s, χ⁻¹) / Γℝ(1−s+κ)`. Bounding `|Γℝ(s+κ)|` by the rotation bound
and `|1/Γℝ(1−s+κ)| = π^{…}|Γ(1−w)| |sin πw|/π` (reflection) also by the rotation bound, both with angle
`π/2 − 1/(|t|+1)`, the factors `e^{∓π|t|/4}` and `|sin| ≤ e^{π|t|/2}` cancel up to `e`:
`|L(z, χ)| ≤ C_q (|ℑz| + 1)^{10} (|ℑz| + 9)`.
-/

open Complex MeasureTheory Set
open scoped Real

namespace TernaryGoldbach.Explicit

theorem sin_ge_four_fifths {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : 4 / 5 * ε ≤ Real.sin ε := by
  have h := Real.sin_bound (x := ε) (by rw [abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at h
  have := (abs_le.1 h).1
  have h2 : ε ^ 2 ≤ 1 := by nlinarith
  have h3 : ε ^ 3 ≤ ε := by nlinarith
  have h5 : ε ^ 5 ≤ ε := by nlinarith [pow_nonneg h0 4]
  nlinarith

/-- The angle `φ_t = π/2 − 1/(|t|+1)`: `cos φ_t ≥ 4/(5(|t|+1))`, `e^{(π/2 − φ_t)|t|} ≤ e`. -/
theorem angle_facts (t : ℝ) :
    0 ≤ π / 2 - 1 / (|t| + 1) ∧ π / 2 - 1 / (|t| + 1) < π / 2 ∧
      4 / (5 * (|t| + 1)) ≤ Real.cos (π / 2 - 1 / (|t| + 1)) ∧
      (π / 2 - (π / 2 - 1 / (|t| + 1))) * |t| ≤ 1 := by
  have ht : 0 < |t| + 1 := by positivity
  have hε0 : 0 < 1 / (|t| + 1) := by positivity
  have hε1 : 1 / (|t| + 1) ≤ 1 := by rw [div_le_one ht]; linarith [abs_nonneg t]
  refine ⟨by linarith [Real.pi_gt_three], by linarith, ?_, ?_⟩
  · rw [Real.cos_pi_div_two_sub]
    have := sin_ge_four_fifths hε0.le hε1
    calc 4 / (5 * (|t| + 1)) = 4 / 5 * (1 / (|t| + 1)) := by field_simp
      _ ≤ _ := this
  · rw [show π / 2 - (π / 2 - 1 / (|t| + 1)) = 1 / (|t| + 1) by ring]
    rw [div_mul_eq_mul_div, one_mul, div_le_one ht]; linarith

/-- `cos^{−a} φ_t ≤ (1.25(|t|+1))^a` for `a ≥ 0`. -/
theorem cos_rpow_neg_le (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (Real.cos (π / 2 - 1 / (|t| + 1))) ^ (-a) ≤ (1.25 * (|t| + 1)) ^ a := by
  obtain ⟨-, -, hcos, -⟩ := angle_facts t
  have ht : 0 < |t| + 1 := by positivity
  have hc0 : 0 < 4 / (5 * (|t| + 1)) := by positivity
  rw [Real.rpow_neg (by linarith), ← Real.inv_rpow (by linarith)]
  refine Real.rpow_le_rpow (inv_nonneg.2 (by linarith)) ?_ ha
  rw [inv_le_comm₀ (by linarith) (by positivity)]
  calc (1.25 * (|t| + 1))⁻¹ = 4 / (5 * (|t| + 1)) := by field_simp; norm_num
    _ ≤ _ := hcos

/-- `|1/Γ(w)| ≤ (1/π) e^{π|ℑw|} |Γ(1−w)|` (reflection), `−4 ≤ ℜw ≤ 5/8`. -/
theorem norm_inv_Gamma_le_refl {w : ℂ} (_h1 : -4 ≤ w.re) (h2 : w.re ≤ 5 / 8) :
    ‖(Complex.Gamma w)⁻¹‖ ≤ 1 / π * Real.exp (π * |w.im|) * ‖Complex.Gamma (1 - w)‖ := by
  by_cases hΓ : Complex.Gamma w = 0
  · rw [hΓ, inv_zero, norm_zero]; positivity
  have hre1 : 0 < (1 - w).re := by simp; linarith
  have hΓ1 : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre1
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have hsin : Complex.sin (π * w) ≠ 0 := by
    intro h; rw [h, div_zero] at hrefl; exact mul_ne_zero hΓ hΓ1 hrefl
  have e : (Complex.Gamma w)⁻¹ = Complex.Gamma (1 - w) * Complex.sin (π * w) / π := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    rw [show Complex.Gamma w * Complex.Gamma (1 - w) * Complex.sin (w * π) =
      (Complex.Gamma w * Complex.Gamma (1 - w)) * Complex.sin (π * w) by ring, hrefl]
    field_simp
  have hsinb : ‖Complex.sin (π * w)‖ ≤ Real.exp (π * |w.im|) := by
    refine (norm_sin_le_exp _).trans (le_of_eq ?_)
    congr 1
    simp [abs_mul, abs_of_pos Real.pi_pos]
  rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc ‖Complex.Gamma (1 - w)‖ * ‖Complex.sin (π * w)‖ / π
      ≤ ‖Complex.Gamma (1 - w)‖ * Real.exp (π * |w.im|) / π := by gcongr
    _ = 1 / π * Real.exp (π * |w.im|) * ‖Complex.Gamma (1 - w)‖ := by ring

/-- `|Γℝ(s')| ≤ 24 e^{−φ_t |t|/2} (1.25(|t|+1))^5` for `3/4 ≤ ℜs' ≤ 10`, `|ℑs'| = |t|`. -/
theorem norm_Gammaℝ_le_poly {s' : ℂ} (h1 : 3 / 4 ≤ s'.re) (h2 : s'.re ≤ 10) :
    ‖Gammaℝ s'‖ ≤ 24 * Real.exp (-((π / 2 - 1 / (|s'.im| + 1)) * |s'.im| / 2)) *
      (1.25 * (|s'.im| + 1)) ^ (5 : ℝ) := by
  obtain ⟨hφ0, hφ, -, -⟩ := angle_facts s'.im
  rw [Gammaℝ_def, norm_mul, norm_cpow_pi]
  have hre : (s' / 2).re = s'.re / 2 := by simp
  have him : (s' / 2).im = s'.im / 2 := by simp
  have hG := norm_Gamma_le_rot (a := s' / 2) (by rw [hre]; linarith) hφ0 hφ
  rw [hre, him, abs_div, abs_two] at hG
  have hpi : π ^ (-s' / 2).re ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    simp; linarith
  have hΓ : Real.Gamma (s'.re / 2) ≤ 24 := Gamma_le_24 (by linarith) (by linarith)
  have hc := cos_rpow_neg_le s'.im (a := s'.re / 2) (by linarith)
  have hc' : (1.25 * (|s'.im| + 1)) ^ (s'.re / 2) ≤ (1.25 * (|s'.im| + 1)) ^ (5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg s'.im]) (by linarith)
  have hexp : Real.exp (-((π / 2 - 1 / (|s'.im| + 1)) * (|s'.im| / 2))) =
      Real.exp (-((π / 2 - 1 / (|s'.im| + 1)) * |s'.im| / 2)) := by ring_nf
  rw [hexp] at hG
  have hΓ0 : 0 ≤ Real.Gamma (s'.re / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  calc π ^ (-s' / 2).re * ‖Complex.Gamma (s' / 2)‖
      ≤ 1 * (Real.exp (-((π / 2 - 1 / (|s'.im| + 1)) * |s'.im| / 2)) * Real.Gamma (s'.re / 2) *
          (Real.cos (π / 2 - 1 / (|s'.im| + 1))) ^ (-(s'.re / 2))) :=
        mul_le_mul hpi hG (norm_nonneg _) (by norm_num)
    _ ≤ 1 * (Real.exp (-((π / 2 - 1 / (|s'.im| + 1)) * |s'.im| / 2)) * 24 *
          (1.25 * (|s'.im| + 1)) ^ (5 : ℝ)) := by
        have hcp : 0 ≤ (Real.cos (π / 2 - 1 / (|s'.im| + 1))) ^ (-(s'.re / 2)) :=
          Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by positivity) (angle_facts s'.im).2.2.1)) _
        have he := Real.exp_pos (-((π / 2 - 1 / (|s'.im| + 1)) * |s'.im| / 2))
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ he.le) (hc.trans hc') hcp (by positivity)
    _ = _ := by ring

theorem pi_rpow_le_208 {x : ℝ} (hx : x ≤ 5 / 8) : π ^ x ≤ 0.48⁻¹ := by
  have : π ^ x ≤ π ^ (5 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hx
  refine this.trans ?_
  have hx0 : 0 ≤ π ^ (5 / 8 : ℝ) := by positivity
  have h8 : (π ^ (5 / 8 : ℝ)) ^ 8 = π ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; norm_num
  have h5 : π ^ 5 ≤ (0.48⁻¹ : ℝ) ^ 8 := by
    have := Real.pi_lt_d2
    calc π ^ 5 ≤ 3.15 ^ 5 := pow_le_pow_left₀ Real.pi_pos.le this.le 5
      _ ≤ (0.48⁻¹ : ℝ) ^ 8 := by norm_num
  rw [← h8] at h5
  exact (pow_le_pow_iff_left₀ hx0 (by norm_num) (by norm_num : (8:ℕ) ≠ 0)).1 h5

/-- `|1/Γℝ(w')| ≤ (24/(0.48π)) e^{π|t|/2} e^{−φ_t|t|/2} (1.25(|t|+1))^5`, `t = ℑw'`, `−8 ≤ ℜw' ≤ 5/4`. -/
theorem norm_inv_Gammaℝ_le_poly {w' : ℂ} (h1 : -8 ≤ w'.re) (h2 : w'.re ≤ 5 / 4) :
    ‖(Gammaℝ w')⁻¹‖ ≤ 24 / (0.48 * π) * Real.exp (π * |w'.im| / 2) *
      Real.exp (-((π / 2 - 1 / (|w'.im| + 1)) * |w'.im| / 2)) * (1.25 * (|w'.im| + 1)) ^ (5 : ℝ) := by
  obtain ⟨hφ0, hφ, -, -⟩ := angle_facts w'.im
  rw [Gammaℝ_def, mul_inv, norm_mul, ← Complex.cpow_neg, norm_cpow_pi]
  have hre : (w' / 2).re = w'.re / 2 := by simp
  have him : (w' / 2).im = w'.im / 2 := by simp
  have hpi : π ^ (-(-w' / 2)).re ≤ 0.48⁻¹ := pi_rpow_le_208 (by simp; linarith)
  have hR := norm_inv_Gamma_le_refl (w := w' / 2) (by rw [hre]; linarith) (by rw [hre]; linarith)
  rw [him, abs_div, abs_two] at hR
  have hre1 : (1 - w' / 2).re = 1 - w'.re / 2 := by simp
  have him1 : (1 - w' / 2).im = -(w'.im / 2) := by simp
  have hG := norm_Gamma_le_rot (a := 1 - w' / 2) (by rw [hre1]; linarith) hφ0 hφ
  rw [hre1, him1, abs_neg, abs_div, abs_two] at hG
  have hΓ : Real.Gamma (1 - w'.re / 2) ≤ 24 := Gamma_le_24 (by linarith) (by linarith)
  have hc := cos_rpow_neg_le w'.im (a := 1 - w'.re / 2) (by linarith)
  have hc' : (1.25 * (|w'.im| + 1)) ^ (1 - w'.re / 2) ≤ (1.25 * (|w'.im| + 1)) ^ (5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg w'.im]) (by linarith)
  have hcp : 0 ≤ (Real.cos (π / 2 - 1 / (|w'.im| + 1))) ^ (-(1 - w'.re / 2)) :=
    Real.rpow_nonneg (le_of_lt (lt_of_lt_of_le (by positivity) (angle_facts w'.im).2.2.1)) _
  have hΓ0 : 0 ≤ Real.Gamma (1 - w'.re / 2) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hexp1 : Real.exp (π * (|w'.im| / 2)) = Real.exp (π * |w'.im| / 2) := by ring_nf
  have hexp2 : Real.exp (-((π / 2 - 1 / (|w'.im| + 1)) * (|w'.im| / 2))) =
      Real.exp (-((π / 2 - 1 / (|w'.im| + 1)) * |w'.im| / 2)) := by ring_nf
  rw [hexp1] at hR; rw [hexp2] at hG
  have hGb : ‖Complex.Gamma (1 - w' / 2)‖ ≤ Real.exp (-((π / 2 - 1 / (|w'.im| + 1)) * |w'.im| / 2)) * 24 *
      (1.25 * (|w'.im| + 1)) ^ (5 : ℝ) := by
    refine hG.trans ?_
    have he := Real.exp_pos (-((π / 2 - 1 / (|w'.im| + 1)) * |w'.im| / 2))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ he.le) (hc.trans hc') hcp (by positivity)
  have hpos : 0 ≤ 1 / π * Real.exp (π * |w'.im| / 2) := by positivity
  calc π ^ (-(-w' / 2)).re * ‖(Complex.Gamma (w' / 2))⁻¹‖
      ≤ 0.48⁻¹ * (1 / π * Real.exp (π * |w'.im| / 2) * ‖Complex.Gamma (1 - w' / 2)‖) :=
        mul_le_mul hpi hR (norm_nonneg _) (by norm_num)
    _ ≤ 0.48⁻¹ * (1 / π * Real.exp (π * |w'.im| / 2) *
          (Real.exp (-((π / 2 - 1 / (|w'.im| + 1)) * |w'.im| / 2)) * 24 *
            (1.25 * (|w'.im| + 1)) ^ (5 : ℝ))) := by
        gcongr
    _ = _ := by field_simp

/-- **Polynomial growth on the left**: for `χ` primitive, `χ ≠ 1`, `−8 ≤ ℜz ≤ 1/4`:
`|L(z, χ)| ≤ 1400 q⁹ (q + 1)(|ℑz| + 9)(1.25(|ℑz| + 1))^{10}`. -/
theorem norm_LFunction_left_poly {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) (hχ1 : χ ≠ 1) {z : ℂ} (h1 : -8 ≤ z.re) (h2 : z.re ≤ 1 / 4) :
    ‖χ.LFunction z‖ ≤ 1400 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|z.im| + 9) *
      (1.25 * (|z.im| + 1)) ^ (10 : ℝ) := by
  have hN : N ≠ 1 := by
    rintro rfl; exact hχ1 (Subsingleton.elim _ _)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set s := 1 - z with hs
  have hz : z = 1 - s := by rw [hs]; ring
  have hsre : s.re = 1 - z.re := by simp [hs]
  have hsim : s.im = -z.im := by simp [hs]
  have hσ1 : 3 / 4 ≤ s.re := by rw [hsre]; linarith
  have hσ2 : s.re ≤ 9 := by rw [hsre]; linarith
  have hχi : χ⁻¹ ≠ 1 := fun h => hχ1 (inv_eq_one.1 h)
  set t := |z.im| with ht
  set φ := π / 2 - 1 / (t + 1) with hφ
  obtain ⟨-, -, -, hφt⟩ := angle_facts z.im
  set P := (1.25 * (t + 1)) ^ (5 : ℝ) with hP
  have hGs : ‖DirichletCharacter.gammaFactor χ⁻¹ s‖ ≤ 24 * Real.exp (-(φ * t / 2)) * P := by
    rcases χ⁻¹.even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      have := norm_Gammaℝ_le_poly (s' := s) hσ1 (by linarith)
      rwa [hsim, abs_neg] at this
    · rw [ho.gammaFactor_def]
      have := norm_Gammaℝ_le_poly (s' := s + 1) (by simp; linarith) (by simp; linarith)
      have e : (s + 1).im = -z.im := by simp [hsim]
      rwa [e, abs_neg] at this
  have hΛ : DirichletCharacter.completedLFunction χ⁻¹ s =
      DirichletCharacter.gammaFactor χ⁻¹ s * χ⁻¹.LFunction s := by
    have hGs0 : DirichletCharacter.gammaFactor χ⁻¹ s ≠ 0 := by
      rcases χ⁻¹.even_or_odd with he | ho
      · rw [he.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by linarith)
      · rw [ho.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ s (Or.inr hN)]
    field_simp
  have hG1 : ‖(DirichletCharacter.gammaFactor χ (1 - s))⁻¹‖ ≤
      24 / (0.48 * π) * Real.exp (π * t / 2) * Real.exp (-(φ * t / 2)) * P := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def, ← hz]; exact norm_inv_Gammaℝ_le_poly h1 (by linarith)
    · rw [ho.gammaFactor_def, ← hz]
      have := norm_inv_Gammaℝ_le_poly (w' := z + 1) (by simp; linarith) (by simp; linarith)
      have e : (z + 1).im = z.im := by simp
      rwa [e] at this
  have hL : χ.LFunction z = (N : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
      (DirichletCharacter.gammaFactor χ⁻¹ s * χ⁻¹.LFunction s) *
        (DirichletCharacter.gammaFactor χ (1 - s))⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hN), hz,
      hχ.completedLFunction_one_sub s, hΛ, div_eq_mul_inv]
  rw [hL, norm_mul, norm_mul, norm_mul, norm_mul, norm_rootNumber hχ, mul_one,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))]
  have hNp : (N : ℝ) ^ (s - 1 / 2).re ≤ (N : ℝ) ^ 9 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by simp; linarith)
  have hLs : ‖χ⁻¹.LFunction s‖ ≤ ((N : ℝ) + 1) * (t + 9) / (3 / 4) := by
    refine (norm_LFunction_le hχi (by linarith)).trans ?_
    have hsn : ‖s‖ ≤ t + 9 := by
      refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
      rw [hsim, abs_neg, abs_of_pos (by linarith : (0:ℝ) < s.re)]; linarith
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsn (by positivity)) (by norm_num) hσ1
  have hexp : Real.exp (-(φ * t / 2)) * (Real.exp (π * t / 2) * Real.exp (-(φ * t / 2))) ≤ Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    have hφt' : (π / 2 - φ) * t ≤ 1 := hφt
    exact Real.exp_le_exp.2 (by linarith)
  have he1 : Real.exp 1 ≤ 2.7182818286 := Real.exp_one_lt_d9.le
  have hP0 : 0 ≤ P := by positivity
  have hPP : P * P = (1.25 * (t + 1)) ^ (10 : ℝ) := by
    rw [hP, ← Real.rpow_add (by positivity)]; norm_num
  have hpi := Real.pi_gt_d2
  have hc : 24 * (24 / (0.48 * π)) * Real.exp 1 ≤ 1040 := by
    rw [div_eq_mul_inv]
    have : (0.48 * π)⁻¹ ≤ (0.48 * 3.14)⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by norm_num)]; nlinarith
    nlinarith [Real.exp_pos 1]
  calc (N : ℝ) ^ (s - 1 / 2).re * (‖DirichletCharacter.gammaFactor χ⁻¹ s‖ * ‖χ⁻¹.LFunction s‖) *
        ‖(DirichletCharacter.gammaFactor χ (1 - s))⁻¹‖
      ≤ (N : ℝ) ^ 9 * ((24 * Real.exp (-(φ * t / 2)) * P) * (((N : ℝ) + 1) * (t + 9) / (3 / 4))) *
          (24 / (0.48 * π) * Real.exp (π * t / 2) * Real.exp (-(φ * t / 2)) * P) := by
        gcongr
    _ = (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (t + 9) * (4 / 3) * (24 * (24 / (0.48 * π))) *
          (Real.exp (-(φ * t / 2)) * (Real.exp (π * t / 2) * Real.exp (-(φ * t / 2)))) * (P * P) := by
        ring
    _ ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (t + 9) * (4 / 3) * (24 * (24 / (0.48 * π))) *
          Real.exp 1 * (P * P) := by gcongr
    _ ≤ 1400 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (t + 9) * (1.25 * (t + 1)) ^ (10 : ℝ) := by
        rw [hPP]
        have hA : 0 ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (t + 9) * (1.25 * (t + 1)) ^ (10 : ℝ) := by positivity
        nlinarith

end TernaryGoldbach.Explicit


