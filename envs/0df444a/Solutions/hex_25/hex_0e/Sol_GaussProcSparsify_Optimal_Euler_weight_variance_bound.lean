-- Prove2me | solution 1 for GaussProcSparsify.Optimal.Euler.weight_variance_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:16:05.777966+00:00
-- url     : https://prove2.me/submissions/d03b7b5f-29a4-4a55-b24e-9a2edd4e3124

import Mathlib
import Definitions.hex_b5.hex_ec.Def_GaussProcSparsify_Optimal_Euler
import Theorems.hex_67.hex_89.Thm_OAI_GaussianPropeller_Translation_stdGaussian_map_add
import Theorems.hex_4c.hex_7b.Thm_ConvexOptimization_prekopa_leindler
import Theorems.hex_ef.hex_c8.Thm_SubdetDiameter_Gauss_stdGaussian_density

open MeasureTheory ProbabilityTheory
open GaussProcSparsify.Optimal GaussProcSparsify.Optimal.Euler

namespace F2VB

theorem F2_shift_lintegral {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ENNReal) (hf : Measurable f)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ x, f (x + v) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (inner ℝ v x - ‖v‖ ^ 2 / 2)) * f x
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have h := OAI.GaussianPropeller.Translation.stdGaussian_map_add (ι := Fin n) v
  rw [← lintegral_map hf (measurable_add_const v), h,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf]
  rfl

theorem F2_exp_lintegral {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (inner ℝ v x - ‖v‖ ^ 2 / 2))
      ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = 1 := by
  have := F2_shift_lintegral (n := n) (fun _ => 1) measurable_const v
  simpa using this.symm

theorem F2_exp_integrable {n : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x => Real.exp (c * inner ℝ x u)) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  have key : ∀ x : EuclideanSpace ℝ (Fin n), Real.exp (c * inner ℝ x u) =
      Real.exp (inner ℝ (c • u) x - ‖c • u‖ ^ 2 / 2) * Real.exp (‖c • u‖ ^ 2 / 2) := by
    intro x
    rw [← Real.exp_add, real_inner_smul_left, real_inner_comm]
    ring_nf
  simp_rw [key]
  simp_rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_mul_const _ (by fun_prop), F2_exp_lintegral, one_mul]
  exact ENNReal.ofReal_lt_top

theorem F2_inner_integrable {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x => inner ℝ x u) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine ((F2_exp_integrable 1 u).add (F2_exp_integrable (-1) u)).mono' (by fun_prop) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.add_apply, one_mul, neg_mul, Real.norm_eq_abs]
  set z := inner ℝ x u
  have h1 := Real.add_one_le_exp z
  have h2 := Real.add_one_le_exp (-z)
  have h3 := Real.exp_pos z
  have h4 := Real.exp_pos (-z)
  rcases le_or_gt 0 z with h | h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_neg h]; linarith

theorem F2_two_add_sq_le (z : ℝ) : 2 + z ^ 2 ≤ Real.exp z + Real.exp (-z) := by
  have hs : Real.exp z + Real.exp (-z) - 2 = (2 * Real.sinh (z / 2)) ^ 2 := by
    rw [Real.sinh_eq]
    have e1 : Real.exp z = Real.exp (z / 2) * Real.exp (z / 2) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-z) = Real.exp (-(z / 2)) * Real.exp (-(z / 2)) := by
      rw [← Real.exp_add]; ring_nf
    have e3 : Real.exp (z / 2) * Real.exp (-(z / 2)) = 1 := by
      rw [← Real.exp_add]; simp
    rw [e1, e2]; nlinarith [e3]
  have hz : z ^ 2 ≤ (2 * Real.sinh (z / 2)) ^ 2 := by
    rcases le_or_gt 0 z with h | h
    · have := Real.self_le_sinh_iff.2 (by linarith : (0:ℝ) ≤ z / 2)
      nlinarith
    · have := Real.sinh_le_self_iff.2 (by linarith : z / 2 ≤ 0)
      nlinarith
  linarith

theorem F2_sq_le_exp_add {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x => (inner ℝ x u) ^ 2) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine ((F2_exp_integrable 1 u).add (F2_exp_integrable (-1) u)).mono' (by fun_prop) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Pi.add_apply, one_mul, neg_mul, Real.norm_eq_abs]
  have := F2_two_add_sq_le (inner ℝ x u)
  rw [abs_of_nonneg (sq_nonneg _)]
  linarith

theorem F2_w_integrable {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Integrable f (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun x => w x * f x) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
  hf.bdd_mul hw.aestronglyMeasurable (c := 1) (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hw0 x)]; exact hw1 x)

theorem F2_wshift {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1) (u : EuclideanSpace ℝ (Fin n)) (l : ℝ) :
    ∫⁻ x, ENNReal.ofReal (w (x + l • u)) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ENNReal.ofReal (Real.exp (-(l ^ 2 * ‖u‖ ^ 2) / 2) *
        ∫ x, w x * Real.exp (l * inner ℝ x u) ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  rw [F2_shift_lintegral (fun x => ENNReal.ofReal (w x)) hw.ennreal_ofReal (l • u),
    ← integral_const_mul]
  have hint : Integrable (fun x => Real.exp (-(l ^ 2 * ‖u‖ ^ 2) / 2) *
      (w x * Real.exp (l * inner ℝ x u))) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
    (F2_w_integrable w hw hw0 hw1 (F2_exp_integrable l u)).const_mul _
  rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => by
    have := hw0 x; positivity)]
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  rw [real_inner_smul_left, real_inner_comm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have : Real.exp (l * inner ℝ x u - l ^ 2 * ‖u‖ ^ 2 / 2) =
      Real.exp (-(l ^ 2 * ‖u‖ ^ 2) / 2) * Real.exp (l * inner ℝ x u) := by
    rw [← Real.exp_add]; ring_nf
  rw [this]; ring

/-- the Gaussian density -/
noncomputable def F2_phi (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖x‖ ^ 2 / 2)

theorem F2_phi_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ F2_phi n x := by
  unfold F2_phi; positivity

theorem F2_phi_meas (n : ℕ) : Measurable (F2_phi n) := by
  unfold F2_phi; fun_prop

theorem F2_to_vol {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : Measurable f)
    (_hf0 : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ∫⁻ x, ENNReal.ofReal (F2_phi n x * f x) := by
  rw [SubdetDiameter.Gauss.stdGaussian_density n,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf.ennreal_ofReal]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity)]
  rfl

theorem F2_phi_mid (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) :
    F2_phi n x * F2_phi n y ≤ F2_phi n ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ^ 2 := by
  unfold F2_phi
  set K := (Real.sqrt (2 * Real.pi))⁻¹ ^ n
  have hK : 0 ≤ K := by positivity
  have hm : ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ≤ ‖x‖ / 2 + ‖y‖ / 2 := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul]; norm_num; ring
  have hm2 : ‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
    have h0 := norm_nonneg ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
    have := pow_le_pow_left₀ h0 hm 2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have he : Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-‖y‖ ^ 2 / 2) ≤
      Real.exp (-‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 / 2) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    push_cast; linarith
  calc K * Real.exp (-‖x‖ ^ 2 / 2) * (K * Real.exp (-‖y‖ ^ 2 / 2))
      = K ^ 2 * (Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-‖y‖ ^ 2 / 2)) := by ring
    _ ≤ K ^ 2 * Real.exp (-‖(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y‖ ^ 2 / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by ring

theorem F2_sqrt_mul_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a * b ≤ c ^ 2) :
    ENNReal.ofReal a ^ (1 / 2 : ℝ) * ENNReal.ofReal b ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal c := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), ENNReal.ofReal_rpow_of_nonneg hb (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← Real.mul_rpow ha hb, ← Real.sqrt_eq_rpow]
  calc Real.sqrt (a * b) ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt h
    _ = c := Real.sqrt_sq hc

theorem F2_pl {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x)
    (hlc : ∀ x y : EuclideanSpace ℝ (Fin n), w x * w y ≤ w ((1 / 2 : ℝ) • (x + y)) ^ 2)
    (u : EuclideanSpace ℝ (Fin n)) (l : ℝ) :
    (∫⁻ x, ENNReal.ofReal (w (x + l • u)) ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) ^ (1 / 2 : ℝ) *
      (∫⁻ x, ENNReal.ofReal (w (x + (-l) • u)) ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) ^ (1 / 2 : ℝ)
      ≤ ∫⁻ x, ENNReal.ofReal (w x) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  rw [F2_to_vol (fun x => w (x + l • u)) (hw.comp (measurable_add_const _)) (fun x => hw0 _),
    F2_to_vol (fun x => w (x + (-l) • u)) (hw.comp (measurable_add_const _)) (fun x => hw0 _),
    F2_to_vol w hw hw0]
  have hPL := ConvexOptimization.prekopa_leindler (n := n) (1 / 2) (by norm_num) (by norm_num)
    (fun x => ENNReal.ofReal (F2_phi n x * w (x + l • u)))
    (fun x => ENNReal.ofReal (F2_phi n x * w (x + (-l) • u)))
    (fun x => ENNReal.ofReal (F2_phi n x * w x))
    (((F2_phi_meas n).mul (hw.comp (measurable_add_const _))).ennreal_ofReal)
    (((F2_phi_meas n).mul (hw.comp (measurable_add_const _))).ennreal_ofReal)
    (((F2_phi_meas n).mul hw).ennreal_ofReal) ?_
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hPL
    exact hPL
  · intro x y
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hmid : (1 / 2 : ℝ) • ((x + l • u) + (y + (-l) • u)) = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
      rw [neg_smul, smul_add, smul_add, smul_add, smul_neg]; abel
    have h1 := hlc (x + l • u) (y + (-l) • u)
    rw [hmid] at h1
    have h2 := F2_phi_mid n x y
    apply F2_sqrt_mul_le (mul_nonneg (F2_phi_nonneg _ _) (hw0 _))
      (mul_nonneg (F2_phi_nonneg _ _) (hw0 _)) (mul_nonneg (F2_phi_nonneg _ _) (hw0 _))
    calc F2_phi n x * w (x + l • u) * (F2_phi n y * w (y + (-l) • u))
        = (F2_phi n x * F2_phi n y) * (w (x + l • u) * w (y + (-l) • u)) := by ring
      _ ≤ F2_phi n ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ^ 2 *
            w ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ^ 2 :=
          mul_le_mul h2 h1 (mul_nonneg (hw0 _) (hw0 _)) (sq_nonneg _)
      _ = _ := by ring

theorem F2_sqrt_mul_le' {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ENNReal.ofReal a ^ (1 / 2 : ℝ) * ENNReal.ofReal b ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal c) :
    a * b ≤ c ^ 2 := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), ENNReal.ofReal_rpow_of_nonneg hb (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hc,
    ← Real.mul_rpow ha hb, ← Real.sqrt_eq_rpow] at h
  have h1 := Real.sq_sqrt (mul_nonneg ha hb)
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  linarith

theorem F2_key {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ) (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hlc : ∀ x y : EuclideanSpace ℝ (Fin n), w x * w y ≤ w ((1 / 2 : ℝ) • (x + y)) ^ 2)
    (u : EuclideanSpace ℝ (Fin n)) (ρ m : ℝ)
    (hρdef : ρ = ∫ x, w x ∂(stdGaussian (EuclideanSpace ℝ (Fin n))))
    (hmdef : m * ρ = ∫ x, w x * inner ℝ x u ∂(stdGaussian (EuclideanSpace ℝ (Fin n))))
    (hρ : 0 < ρ) (l : ℝ) :
    l ^ 2 * ∫ x, w x * (inner ℝ x u - m) ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      (Real.exp (l ^ 2 * ‖u‖ ^ 2) - 1) * ρ := by
  set μ := stdGaussian (EuclideanSpace ℝ (Fin n)) with hμ
  set G : ℝ → ℝ := fun l => ∫ x, w x * Real.exp (l * inner ℝ x u) ∂μ with hGdef
  have hG0 : ∀ l, 0 ≤ G l := fun l =>
    integral_nonneg fun x => mul_nonneg (hw0 x) (Real.exp_pos _).le
  have hXi := F2_inner_integrable u
  have hwint : Integrable w μ := by
    have := F2_w_integrable w hw hw0 hw1 (integrable_const (1 : ℝ) (μ := μ))
    simpa using this
  have hlin0 : ∫⁻ x, ENNReal.ofReal (w x) ∂μ = ENNReal.ofReal ρ := by
    rw [hρdef, ofReal_integral_eq_lintegral_ofReal hwint (Filter.Eventually.of_forall hw0)]
  have hpl := F2_pl w hw hw0 hlc u l
  rw [F2_wshift w hw hw0 hw1 u l, F2_wshift w hw hw0 hw1 u (-l), hlin0] at hpl
  have hGG := F2_sqrt_mul_le' (mul_nonneg (Real.exp_pos _).le (hG0 l))
    (mul_nonneg (Real.exp_pos _).le (hG0 (-l))) hρ.le hpl
  set s := l ^ 2 * ‖u‖ ^ 2
  have hE : Real.exp (-(l ^ 2 * ‖u‖ ^ 2) / 2) * Real.exp (-((-l) ^ 2 * ‖u‖ ^ 2) / 2) =
      Real.exp (-s) := by
    rw [← Real.exp_add, neg_sq]; congr 1; simp only [s]; ring
  have hGG2 : G l * G (-l) ≤ Real.exp s * ρ ^ 2 := by
    have h3 : Real.exp (-s) * (G l * G (-l)) ≤ ρ ^ 2 := by
      rw [← hE]; linarith [hGG]
    have h4 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    calc G l * G (-l) = Real.exp s * (Real.exp (-s) * (G l * G (-l))) := by
          rw [← mul_assoc, h4, one_mul]
      _ ≤ Real.exp s * ρ ^ 2 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  -- the two tilted integrals
  set X : EuclideanSpace ℝ (Fin n) → ℝ := fun x => inner ℝ x u with hXdef
  set I1 := ∫ x, w x * Real.exp (l * (X x - m)) ∂μ
  set I2 := ∫ x, w x * Real.exp (-l * (X x - m)) ∂μ
  have hI1 : I1 = Real.exp (-(l * m)) * G l := by
    simp only [I1, hGdef]
    rw [← integral_const_mul]; congr 1; funext x
    rw [show l * (X x - m) = l * X x + -(l * m) by ring, Real.exp_add]; ring
  have hI2 : I2 = Real.exp (l * m) * G (-l) := by
    simp only [I2, hGdef]
    rw [← integral_const_mul]; congr 1; funext x
    rw [show -l * (X x - m) = -l * X x + l * m by ring, Real.exp_add]; ring
  have hprod : I1 * I2 = G l * G (-l) := by
    rw [hI1, hI2]
    have : Real.exp (-(l * m)) * Real.exp (l * m) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-(l * m)) * G l * (Real.exp (l * m) * G (-l))
        = (Real.exp (-(l * m)) * Real.exp (l * m)) * (G l * G (-l)) := by ring
      _ = G l * G (-l) := by rw [this, one_mul]
  -- integrability
  have hwX : Integrable (fun x => w x * X x) μ := F2_w_integrable w hw hw0 hw1 hXi
  have hexpY : ∀ c : ℝ, Integrable (fun x => w x * Real.exp (c * (X x - m))) μ := by
    intro c
    have h := (F2_exp_integrable (n := n) c u).const_mul (Real.exp (-(c * m)))
    refine F2_w_integrable w hw hw0 hw1 ?_
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [X]
    rw [← Real.exp_add]; ring_nf
  have hY2 : Integrable (fun x => w x * (X x - m) ^ 2) μ := by
    refine F2_w_integrable w hw hw0 hw1 ?_
    have h := ((F2_sq_le_exp_add u).sub (hXi.const_mul (2 * m))).add (integrable_const (m ^ 2))
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [X, Pi.add_apply, Pi.sub_apply]; ring
  -- ρ ≤ I1, ρ ≤ I2
  have hmean : ∀ c : ℝ, ∫ x, w x * (1 + c * (X x - m)) ∂μ = ρ := by
    intro c
    have : (fun x => w x * (1 + c * (X x - m))) =
        fun x => (w x + c * (w x * X x)) - (c * m) * w x := by funext x; ring
    rw [this, integral_sub (f := fun x => w x + c * (w x * X x)) (g := fun x => (c * m) * w x)
        (hwint.add (hwX.const_mul c)) (hwint.const_mul (c * m)),
      integral_add (f := w) (g := fun x => c * (w x * X x)) hwint (hwX.const_mul c), integral_const_mul, integral_const_mul, ← hmdef, ← hρdef]
    ring
  have hge : ∀ c : ℝ, ρ ≤ ∫ x, w x * Real.exp (c * (X x - m)) ∂μ := by
    intro c
    rw [← hmean c]
    refine integral_mono ?_ (hexpY c) fun x => ?_
    · have : (fun x => w x * (1 + c * (X x - m))) =
          fun x => (w x + c * (w x * X x)) - (c * m) * w x := by funext x; ring
      rw [this]; exact (hwint.add (hwX.const_mul c)).sub (hwint.const_mul _)
    · exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (c * (X x - m))]) (hw0 x)
  have hI1ge : ρ ≤ I1 := hge l
  have hI2ge : ρ ≤ I2 := hge (-l)
  set Q := ∫ x, w x * (X x - m) ^ 2 ∂μ
  have hsum : 2 * ρ + l ^ 2 * Q ≤ I1 + I2 := by
    have e1 : 2 * ρ + l ^ 2 * Q = ∫ x, (2 * w x + l ^ 2 * (w x * (X x - m) ^ 2)) ∂μ := by
      rw [integral_add (hwint.const_mul 2) (hY2.const_mul _), integral_const_mul,
        integral_const_mul, ← hρdef]
    have e2 : I1 + I2 = ∫ x, (w x * Real.exp (l * (X x - m)) +
        w x * Real.exp (-l * (X x - m))) ∂μ := (integral_add (hexpY l) (hexpY (-l))).symm
    rw [e1, e2]
    refine integral_mono ((hwint.const_mul 2).add (hY2.const_mul _))
      ((hexpY l).add (hexpY (-l))) fun x => ?_
    have h := F2_two_add_sq_le (l * (X x - m))
    have hw' := hw0 x
    rw [show -l * (X x - m) = -(l * (X x - m)) by ring]
    have : w x * (2 + (l * (X x - m)) ^ 2) ≤
        w x * (Real.exp (l * (X x - m)) + Real.exp (-(l * (X x - m)))) :=
      mul_le_mul_of_nonneg_left h hw'
    linarith [this]
  have hA : 0 ≤ (I1 - ρ) * (I2 - ρ) := mul_nonneg (by linarith) (by linarith)
  have h3 : ρ * (2 * ρ + l ^ 2 * Q) ≤ ρ * (I1 + I2) := mul_le_mul_of_nonneg_left hsum hρ.le
  have h5 : ρ * (l ^ 2 * Q) ≤ ρ * ((Real.exp s - 1) * ρ) := by
    nlinarith [hA, h3, hGG2, hprod]
  exact le_of_mul_le_mul_left h5 hρ

end F2VB

open F2VB in
theorem solution {n : ℕ} (w : Vec n → ℝ)
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hw1 : ∀ x, w x ≤ 1)
    (hlc : ∀ x y : Vec n, w x * w y ≤ w ((1 / 2 : ℝ) • (x + y)) ^ 2) (u : Vec n) :
    ∫ g, w g * (inner ℝ g u - (∫ g', w g' * inner ℝ g' u ∂gaussian n) /
        (∫ g', w g' ∂gaussian n)) ^ 2 ∂gaussian n ≤
      (∫ g, w g ∂gaussian n) * ‖u‖ ^ 2 := by
  unfold gaussian
  set μ := stdGaussian (Vec n)
  set ρ := ∫ g, w g ∂μ with hρdef
  set m := (∫ g', w g' * inner ℝ g' u ∂μ) / ρ with hmdef
  have hwint : Integrable w μ := by
    have := F2_w_integrable w hw hw0 hw1 (integrable_const (1 : ℝ) (μ := μ))
    simpa using this
  rcases (integral_nonneg hw0 : 0 ≤ ρ).eq_or_lt with h0 | hpos
  · have hae : w =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hw0 hwint).1 h0.symm
    have hρ0 : ρ = 0 := h0.symm
    rw [hρ0, zero_mul]
    refine le_of_eq (integral_eq_zero_of_ae ?_)
    filter_upwards [hae] with x hx
    simp [hx]
  · have hm : m * ρ = ∫ g', w g' * inner ℝ g' u ∂μ := by
      have hρne : ρ ≠ 0 := hpos.ne'
      rw [hmdef, div_mul_cancel₀ _ hρne]
    have hkey := F2_key w hw hw0 hw1 hlc u ρ m hρdef hm hpos
    set Q := ∫ x, w x * (inner ℝ x u - m) ^ 2 ∂μ
    set c := ‖u‖ ^ 2
    have hc : 0 ≤ c := by positivity
    by_contra hQ
    push Not at hQ
    set δ := Q - ρ * c
    have hδ : 0 < δ := by simp only [δ]; linarith
    set t := min 1 (min (1 / (c + 1)) (δ / (c ^ 2 * ρ + 1)))
    have hcρ : 0 ≤ c ^ 2 * ρ := by positivity
    have htpos : 0 < t := by
      simp only [t]; apply lt_min one_pos; apply lt_min <;> positivity
    have ht1 : t * (c + 1) ≤ 1 := by
      have : t ≤ 1 / (c + 1) := (min_le_right _ _).trans (min_le_left _ _)
      rwa [le_div_iff₀ (by positivity)] at this
    have ht2 : t * (c ^ 2 * ρ + 1) ≤ δ := by
      have : t ≤ δ / (c ^ 2 * ρ + 1) := (min_le_right _ _).trans (min_le_right _ _)
      rwa [le_div_iff₀ (by positivity)] at this
    have hk := hkey (Real.sqrt t)
    rw [Real.sq_sqrt htpos.le] at hk
    have htc : |t * c| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    have hexp := Real.abs_exp_sub_one_sub_id_le htc
    have hexp' : Real.exp (t * c) - 1 ≤ t * c + (t * c) ^ 2 := by
      have := (abs_le.1 hexp).2; linarith
    have h6 : t * Q ≤ t * (ρ * c + t * c ^ 2 * ρ) := by
      have := mul_le_mul_of_nonneg_right hexp' hpos.le
      nlinarith [this, hk]
    have h7 : Q ≤ ρ * c + t * c ^ 2 * ρ := le_of_mul_le_mul_left h6 htpos
    have h8 : t * c ^ 2 * ρ < δ := by nlinarith [ht2, htpos]
    simp only [δ] at h8
    linarith
