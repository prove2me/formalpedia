-- Prove2me | Definitions.hex_47.hex_85.Def_NSP_U6
-- name    : NSP_U6
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:17:54.0816+00:00
-- url     : https://prove2.me/theorems/47853df4-18f1-4fde-bcdb-8e22a8eb3987
-- title:
--   Mixed-norm Gaussian movement (Theorem 9) with uniform constants
-- statement:
--   Support library (part 6). Proves Theorem 9 of the paper with an explicit constant depending only on a lower bound $\beta$ for -1$: for nested bodies in the unit $\ell_a$ ball, the exact mixed-norm Gaussian centers move at most \beta H^{1/b-1/a+1/2}(1+\sqrt{L_d}\log(2H)^{1-1/b})$ in total $\ell_b$ distance, via the unified charge (Lemma 22), Danskin's theorem and Gaussian integration by parts.
-- source:
--   Martinez-Rubio, Guzman: Stable Movement for Nondual Lipschitz Convex Optimization (mission resource); formalization support library

import Definitions.hex_33.hex_77.Def_NSP_U2
import Theorems.hex_10.hex_12.Thm_HighDimProb_RandomProcesses_gaussian_pi_integration_by_parts

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.MOV

open NSI

variable {d : ℕ}

instance instProbGaussianMOV : IsProbabilityMeasure (gaussian d) := by
  unfold gaussian; infer_instance

theorem dotV_cont (a : Vec d) : Continuous (fun z : Vec d => dotV a z) := by
  unfold dotV
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

theorem map_dot (a : Vec d) (ha : ∑ i, a i ^ 2 = 1) :
    (gaussian d).map (fun z => dotV a z) = gaussianReal 0 1 := by
  have hfac : (fun z : Vec d => dotV a z) =
      (innerSL ℝ (WithLp.toLp 2 a : EuclideanSpace ℝ (Fin d))) ∘ (WithLp.toLp 2) := by
    ext z; simp [dotV, PiLp.inner_apply, mul_comm]
  rw [hfac, ← Measure.map_map (by fun_prop) (by fun_prop)]
  unfold gaussian
  rw [map_pi_eq_stdGaussian, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq]
  simp [ha]

theorem integral_exp_sq : Integrable (fun x : ℝ => Real.exp (x ^ 2 / 4)) (gaussianReal 0 1) ∧
    ∫ x, Real.exp (x ^ 2 / 4) ∂(gaussianReal 0 1) = Real.sqrt 2 := by
  have key : ∀ x : ℝ, gaussianPDFReal 0 1 x * Real.exp (x ^ 2 / 4) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1/4) * x ^ 2) := by
    intro x
    rw [gaussianPDFReal, mul_assoc, ← Real.exp_add]
    congr 2
    · simp
    · simp; ring
  constructor
  · rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp only [toReal_gaussianPDF, smul_eq_mul, key]
    exact (integrable_exp_neg_mul_sq (by norm_num)).const_mul _
  · rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul, key]
    rw [integral_const_mul, integral_gaussian]
    rw [show Real.pi / (1/4) = 2 * Real.pi * 2 by ring, Real.sqrt_mul (show (0:ℝ) ≤ 2 * Real.pi by positivity) 2]
    have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
    rw [← mul_assoc, inv_mul_cancel₀ this.ne', one_mul]

theorem dot_exp (a : Vec d) (ha : ∑ i, a i ^ 2 = 1) :
    Integrable (fun z => Real.exp (dotV a z ^ 2 / 4)) (gaussian d) ∧
    ∫ z, Real.exp (dotV a z ^ 2 / 4) ∂(gaussian d) = Real.sqrt 2 := by
  have hm : AEMeasurable (fun z : Vec d => dotV a z) (gaussian d) :=
    (dotV_cont a).measurable.aemeasurable
  have hc : AEStronglyMeasurable (fun x : ℝ => Real.exp (x ^ 2 / 4))
      ((gaussian d).map (fun z => dotV a z)) := by fun_prop
  obtain ⟨h1, h2⟩ := integral_exp_sq
  constructor
  · have := (integrable_map_measure hc hm).1 (by rw [map_dot a ha]; exact h1)
    exact this
  · rw [← integral_map hm hc, map_dot a ha, h2]

theorem dot_single (i : Fin d) (z : Vec d) : dotV (Pi.single i 1) z = z i := by
  unfold dotV
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem sum_single_sq (i : Fin d) : ∑ j, (Pi.single i (1 : ℝ) : Vec d) j ^ 2 = 1 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

noncomputable def Yh {ι : Type*} (s : Finset ι) (X : ι → Vec d → ℝ) (z : Vec d) : ℝ :=
  4 * (Real.log (s.card * Real.sqrt 2) +
    (∑ t ∈ s, Real.exp (X t z ^ 2 / 4)) / (s.card * Real.sqrt 2) - 1)

theorem Yh_ge {ι : Type*} (s : Finset ι) (X : ι → Vec d → ℝ) (z : Vec d) {t : ι}
    (ht : t ∈ s) : X t z ^ 2 ≤ Yh s X z := by
  have hc : 0 < (s.card : ℝ) * Real.sqrt 2 := by
    have : 0 < s.card := Finset.card_pos.2 ⟨t, ht⟩
    positivity
  set W := ∑ t ∈ s, Real.exp (X t z ^ 2 / 4)
  have hW : Real.exp (X t z ^ 2 / 4) ≤ W :=
    Finset.single_le_sum (f := fun t => Real.exp (X t z ^ 2 / 4))
      (fun _ _ => (Real.exp_pos _).le) ht
  have hWp : 0 < W := lt_of_lt_of_le (Real.exp_pos _) hW
  have h1 : X t z ^ 2 / 4 ≤ Real.log W := by
    rw [← Real.log_exp (X t z ^ 2 / 4)]
    exact Real.log_le_log (Real.exp_pos _) hW
  have h2 : Real.log W = Real.log (s.card * Real.sqrt 2) + Real.log (W / (s.card * Real.sqrt 2)) := by
    rw [Real.log_div hWp.ne' hc.ne']; ring
  have h3 := Real.log_le_sub_one_of_pos (div_pos hWp hc)
  unfold Yh
  linarith

theorem Yh_int {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (X : ι → Vec d → ℝ)
    (hX : ∀ t ∈ s, Integrable (fun z => Real.exp (X t z ^ 2 / 4)) (gaussian d) ∧
      ∫ z, Real.exp (X t z ^ 2 / 4) ∂(gaussian d) = Real.sqrt 2) :
    Integrable (Yh s X) (gaussian d) ∧
    ∫ z, Yh s X z ∂(gaussian d) = 4 * Real.log (s.card * Real.sqrt 2) := by
  have hc : 0 < (s.card : ℝ) * Real.sqrt 2 := by
    have : 0 < s.card := Finset.card_pos.2 hs
    positivity
  have hW : Integrable (fun z => ∑ t ∈ s, Real.exp (X t z ^ 2 / 4)) (gaussian d) :=
    integrable_finsetSum _ (fun t ht => (hX t ht).1)
  have hWi : ∫ z, ∑ t ∈ s, Real.exp (X t z ^ 2 / 4) ∂(gaussian d) = s.card * Real.sqrt 2 := by
    rw [integral_finsetSum _ (fun t ht => (hX t ht).1)]
    rw [Finset.sum_congr rfl (fun t ht => (hX t ht).2)]
    simp
  have hI : Integrable (Yh s X) (gaussian d) := by
    unfold Yh
    exact ((integrable_const _).add (hW.div_const _)).sub (integrable_const _) |>.const_mul _
  refine ⟨hI, ?_⟩
  unfold Yh
  set c := (s.card : ℝ) * Real.sqrt 2
  set W := fun z => ∑ t ∈ s, Real.exp (X t z ^ 2 / 4)
  have e1 : ∫ z, (Real.log c + W z / c - 1) ∂(gaussian d) = Real.log c + (∫ z, W z ∂(gaussian d)) / c - 1 := by
    rw [integral_sub (f := fun z => Real.log c + W z / c) (g := fun _ => (1:ℝ))
      ((integrable_const _).add (hW.div_const _)) (integrable_const _),
      integral_add (f := fun _ => Real.log c) (g := fun z => W z / c) (integrable_const _)
      (hW.div_const _), integral_div]
    simp
  rw [integral_const_mul, e1, hWi, div_self hc.ne']
  ring

theorem sum_abs_rpow_one (x : Vec d) : nrm 1 x = ∑ i, |x i| := by
  unfold nrm powSum; simp

theorem nrm_two_sq (x : Vec d) : nrm 2 x ^ 2 = ∑ i, x i ^ 2 := by
  unfold nrm powSum
  have h0 : 0 ≤ ∑ i, |x i| ^ (2:ℝ) := Finset.sum_nonneg fun i _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
  have e : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
  rw [e, Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.rpow_two, sq_abs]

theorem interp {b : ℝ} (hb1 : 1 < b) (hb2 : b ≤ 2) (x : Vec d) :
    nrm b x ≤ nrm 1 x ^ (2 / b - 1) * nrm 2 x ^ (2 - 2 / b) := by
  rcases hb2.lt_or_eq with hb2 | hb2
  · have hA : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hB : 0 ≤ ∑ i, |x i| ^ (2:ℝ) := Finset.sum_nonneg fun i _ => by positivity
    have hb0 : b ≠ 0 := by linarith
    have hb1' : b - 1 ≠ 0 := by linarith
    have hb2' : 2 - b ≠ 0 := by linarith
    have hpq : Real.HolderConjugate (1 / (2 - b)) (1 / (b - 1)) := by
      rw [Real.holderConjugate_iff]
      constructor
      · rw [lt_div_iff₀ (by linarith)]; linarith
      · rw [one_div, one_div, inv_inv, inv_inv]; ring
    have hh := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
      (f := fun i => |x i| ^ (2 - b)) (g := fun i => |x i| ^ (2 * b - 2))
      (fun i _ => by positivity) (fun i _ => by positivity)
    have e1 : ∀ i, |x i| ^ (2 - b) * |x i| ^ (2 * b - 2) = |x i| ^ b := by
      intro i
      rw [← Real.rpow_add' (abs_nonneg _) (by linarith)]
      congr 1; ring
    have e2 : ∀ i, (|x i| ^ (2 - b)) ^ (1 / (2 - b)) = |x i| := by
      intro i
      rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hb2', Real.rpow_one]
    have e3 : ∀ i, (|x i| ^ (2 * b - 2)) ^ (1 / (b - 1)) = |x i| ^ (2:ℝ) := by
      intro i
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1; field_simp
    simp only [e1, e2, e3, one_div_one_div] at hh
    rw [sum_abs_rpow_one]
    unfold nrm powSum
    calc (∑ i, |x i| ^ b) ^ (1 / b)
        ≤ ((∑ i, |x i|) ^ (2 - b) * (∑ i, |x i| ^ (2:ℝ)) ^ (b - 1)) ^ (1 / b) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity) hh (by positivity)
      _ = (∑ i, |x i|) ^ ((2 - b) * (1 / b)) * (∑ i, |x i| ^ (2:ℝ)) ^ ((b - 1) * (1 / b)) := by
          rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hA, Real.rpow_mul hB]
      _ = (∑ i, |x i|) ^ (2 / b - 1) * ((∑ i, |x i| ^ (2:ℝ)) ^ (1 / 2 : ℝ)) ^ (2 - 2 / b) := by
          rw [← Real.rpow_mul hB]
          congr 2
          · field_simp
          · field_simp
  · subst hb2
    norm_num

theorem holder_sum {ι : Type*} (s : Finset ι) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1)
    (A B : ι → ℝ) (hA : ∀ t ∈ s, 0 ≤ A t) (hB : ∀ t ∈ s, 0 ≤ B t) {X Y : ℝ} (hX : 0 < X)
    (hY : 0 < Y) (hAX : ∑ t ∈ s, A t ≤ X) (hBY : ∑ t ∈ s, B t ≤ Y) :
    ∑ t ∈ s, A t ^ θ * B t ^ (1 - θ) ≤ X ^ θ * Y ^ (1 - θ) := by
  have key : ∀ t ∈ s, A t ^ θ * B t ^ (1 - θ) ≤
      X ^ θ * Y ^ (1 - θ) * (θ * (A t / X) + (1 - θ) * (B t / Y)) := by
    intro t ht
    have := Real.geom_mean_le_arith_mean2_weighted h0 (by linarith : 0 ≤ 1 - θ)
      (div_nonneg (hA t ht) hX.le) (div_nonneg (hB t ht) hY.le) (by ring)
    rw [Real.div_rpow (hA t ht) hX.le, Real.div_rpow (hB t ht) hY.le] at this
    have hXp : 0 < X ^ θ := Real.rpow_pos_of_pos hX _
    have hYp : 0 < Y ^ (1 - θ) := Real.rpow_pos_of_pos hY _
    calc A t ^ θ * B t ^ (1 - θ) = X ^ θ * Y ^ (1 - θ) *
          (A t ^ θ / X ^ θ * (B t ^ (1 - θ) / Y ^ (1 - θ))) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  calc ∑ t ∈ s, A t ^ θ * B t ^ (1 - θ)
      ≤ ∑ t ∈ s, X ^ θ * Y ^ (1 - θ) * (θ * (A t / X) + (1 - θ) * (B t / Y)) :=
        Finset.sum_le_sum key
    _ = X ^ θ * Y ^ (1 - θ) * (θ * ((∑ t ∈ s, A t) / X) + (1 - θ) * ((∑ t ∈ s, B t) / Y)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          Finset.sum_div, Finset.sum_div]
    _ ≤ X ^ θ * Y ^ (1 - θ) * (θ * 1 + (1 - θ) * 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := div_le_one_of_le₀ hAX hX.le
        have := div_le_one_of_le₀ hBY hY.le
        nlinarith
    _ = X ^ θ * Y ^ (1 - θ) := by ring

theorem exists_unit (hd : 0 < d) (x : Vec d) :
    ∃ a : Vec d, ∑ i, a i ^ 2 = 1 ∧ dotV a x = nrm 2 x := by
  by_cases hx : x = 0
  · refine ⟨Pi.single ⟨0, hd⟩ 1, sum_single_sq _, ?_⟩
    subst hx
    rw [nrm_zero (by norm_num)]
    simp [dotV]
  · have hn : 0 < nrm 2 x := lt_of_le_of_ne (nrm_nonneg _ _)
      (fun h => hx ((nrm_eq_zero (by norm_num) x).1 h.symm))
    refine ⟨(1 / nrm 2 x) • x, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← nrm_two_sq]
      field_simp
    · simp only [dotV, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      have : ∑ i, x i * x i = nrm 2 x ^ 2 := by rw [nrm_two_sq]; simp [sq]
      rw [this]; field_simp

theorem jensen_nrm {e : ℝ} (he : 1 ≤ e) {f : Vec d → Vec d} (hf : Integrable f (gaussian d))
    (hg : Integrable (fun z => nrm e (f z)) (gaussian d)) :
    nrm e (∫ z, f z ∂(gaussian d)) ≤ ∫ z, nrm e (f z) ∂(gaussian d) :=
  (nrm_convex he).map_integral_le (nrm_continuous (by linarith)).continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) hf hg

theorem L_pos (d : ℕ) : 1 ≤ L d := by
  unfold L
  have : 0 < Real.log (2 * (d : ℝ) + 2) := Real.log_pos (by have := (Nat.cast_nonneg d : (0:ℝ) ≤ d); linarith)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 this).ne'

theorem log_le_L (d : ℕ) {y : ℝ} (hy : 0 < y) (h : y ≤ 2 * d + 2) : Real.log y ≤ L d := by
  unfold L
  exact (Real.log_le_log hy h).trans (Nat.le_ceil _)

theorem card_fac (hd : 0 < d) : (d : ℝ) ^ (1 / 1 - 1 / (1 + 1 / L d)) ≤ 3 := by
  have hL := L_pos d
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have e : (1 / 1 - 1 / (1 + 1 / L d)) = 1 / (L d + 1) := by field_simp; ring
  rw [e, Real.rpow_def_of_pos hdp]
  have h1 : Real.log d ≤ L d := log_le_L d hdp (by linarith)
  have h2 : Real.log d * (1 / (L d + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by linarith)]; linarith
  calc Real.exp (Real.log d * (1 / (L d + 1))) ≤ Real.exp 1 := Real.exp_le_exp.2 h2
    _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith

end NSI.MOV
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.MOV

open NSI

variable {d : ℕ}

theorem dotV_smul_right (x y : Vec d) (c : ℝ) : dotV x (c • y) = c * dotV x y := by
  unfold dotV
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem dotV_add_right (x y z : Vec d) : dotV x (y + z) = dotV x y + dotV x z := by
  unfold dotV
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

theorem dotV_sub_left (x y z : Vec d) : dotV (x - y) z = dotV x z - dotV y z := by
  unfold dotV
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem dotV_sub_right (x y z : Vec d) : dotV x (y - z) = dotV x y - dotV x z := by
  unfold dotV
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem dotV_comm (x y : Vec d) : dotV x y = dotV y x := by
  unfold dotV
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem half_mid {r : ℝ} (hr1 : 1 < r) (hr2 : r ≤ 2) (x y : Vec d) :
    nrm r ((1 / 2 : ℝ) • (x + y)) ^ 2 / 2 + (r - 1) / 8 * nrm r (x - y) ^ 2 ≤
      (nrm r x ^ 2 / 2 + nrm r y ^ 2 / 2) / 2 := by
  set m : Vec d := (1 / 2 : ℝ) • (x + y) with hm
  have h1 := halfsq_strong hr1 hr2 m x
  have h2 := halfsq_strong hr1 hr2 m y
  have e1 : x - m = (1 / 2 : ℝ) • (x - y) := by
    ext i; simp only [hm, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have e2 : y - m = (-1 / 2 : ℝ) • (x - y) := by
    ext i; simp only [hm, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  rw [e1, dotV_smul_right, nrm_smul (e := r) (by linarith) (1 / 2) (x - y)] at h1
  rw [e2, dotV_smul_right, nrm_smul (e := r) (by linarith) (-1 / 2) (x - y)] at h2
  have a1 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have a2 : |(-1 / 2 : ℝ)| = 1 / 2 := by norm_num
  rw [a1] at h1
  rw [a2] at h2
  nlinarith [h1, h2]

theorem liftK_mid (P : SP) (hb1 : 1 < P.b) (K : Set (Vec d)) (hKc : Convex ℝ K)
    {w w' : Vec d × Vec d} (hw : w ∈ liftK P K) (hw' : w' ∈ liftK P K) :
    ((1 / 2 : ℝ) • (w.1 + w'.1), (1 / 2 : ℝ) • (w.2 + w'.2)) ∈ liftK P K := by
  obtain ⟨hK, h1, hb⟩ := hw
  obtain ⟨hK', h1', hb'⟩ := hw'
  refine ⟨?_, ?_, ?_⟩
  · have := hKc hK hK' (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert this using 1
    simp only [smul_add]
    abel
  · have := (nrm_convex (d := d) (le_refl (1 : ℝ))).2 (Set.mem_univ w.1) (Set.mem_univ w'.1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    show nrm 1 ((1 / 2 : ℝ) • (w.1 + w'.1)) ≤ P.R1
    rw [smul_add]
    linarith
  · have := (nrm_convex (d := d) hb1.le).2 (Set.mem_univ w.2) (Set.mem_univ w'.2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    show nrm P.b ((1 / 2 : ℝ) • (w.2 + w'.2)) ≤ P.Rb
    rw [smul_add]
    linarith

theorem Fobj_mid (P : SP) (hb1 : 1 < P.b) (hb2 : P.b ≤ 2) (hs1 : 1 < P.s) (hs2 : P.s ≤ 2)
    (hmu : 0 < P.mu) (g : Vec d) (w w' : Vec d × Vec d) :
    Fobj P g ((1 / 2 : ℝ) • (w.1 + w'.1)) ((1 / 2 : ℝ) • (w.2 + w'.2)) +
      ((P.b - 1) * nrm P.b (w.2 - w'.2) ^ 2 + P.mu * (P.s - 1) * nrm P.s (w.1 - w'.1) ^ 2) / 8
      ≤ (Fobj P g w.1 w.2 + Fobj P g w'.1 w'.2) / 2 := by
  have hv := half_mid hb1 hb2 w.2 w'.2
  have hu := half_mid hs1 hs2 w.1 w'.1
  have hu' := mul_le_mul_of_nonneg_left hu hmu.le
  unfold Fobj
  rw [dotV_smul_right, dotV_add_right]
  nlinarith [hv, hu']

theorem opt_gap (P : SP) (hb1 : 1 < P.b) (hb2 : P.b ≤ 2) (hs1 : 1 < P.s) (hs2 : P.s ≤ 2)
    (hmu : 0 < P.mu) (K : Set (Vec d)) (hKc : Convex ℝ K) (g : Vec d) {w w' : Vec d × Vec d}
    (hw : IsOpt P K g w) (hw' : w' ∈ liftK P K) :
    ((P.b - 1) * nrm P.b (w.2 - w'.2) ^ 2 + P.mu * (P.s - 1) * nrm P.s (w.1 - w'.1) ^ 2) / 4
      ≤ Fobj P g w'.1 w'.2 - Fobj P g w.1 w.2 := by
  have hm := hw.2 _ (liftK_mid P hb1 K hKc hw.1 hw')
  have := Fobj_mid P hb1 hb2 hs1 hs2 hmu g w w'
  simp only at hm
  linarith

def PG (P : SP) : Prop :=
  1 ≤ P.a ∧ 1 < P.b ∧ P.b ≤ 2 ∧ 1 < P.s ∧ P.s ≤ 2 ∧ 0 < P.mu ∧ 0 < P.eta ∧ 0 < P.R1 ∧
    0 < P.Rb ∧ P.mu * P.R1 ^ 2 = P.Rb ^ 2

def KG (P : SP) (K : Set (Vec d)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (liftK P K).Nonempty

noncomputable def mval (P : SP) (K : Set (Vec d)) (g : Vec d) : ℝ :=
  Fobj P g (wstar P K g).1 (wstar P K g).2

theorem ws_opt {P : SP} (hP : PG P) {K : Set (Vec d)} (hK : KG P K) (g : Vec d) :
    IsOpt P K g (wstar P K g) := by
  obtain ⟨ha, hb1, hb2, hs1, hs2, hmu, -⟩ := hP
  exact (wstar_spec P ha hb1 hb2 hs1 hs2 hmu K hK.1 hK.2.1 hK.2.2).1 g

theorem ws_cont {P : SP} (hP : PG P) {K : Set (Vec d)} (hK : KG P K) :
    Continuous (wstar P K) := by
  obtain ⟨ha, hb1, hb2, hs1, hs2, hmu, -⟩ := hP
  exact (wstar_spec P ha hb1 hb2 hs1 hs2 hmu K hK.1 hK.2.1 hK.2.2).2.2

theorem liftK_mono (P : SP) {K K' : Set (Vec d)} (h : K' ⊆ K) : liftK P K' ⊆ liftK P K :=
  fun _ hw => ⟨h hw.1, hw.2⟩

theorem step_gap {P : SP} (hP : PG P) {K K' : Set (Vec d)} (hK : KG P K) (hK' : KG P K')
    (hsub : K' ⊆ K) (g : Vec d) :
    ((P.b - 1) * nrm P.b ((wstar P K g).2 - (wstar P K' g).2) ^ 2 +
        P.mu * (P.s - 1) * nrm P.s ((wstar P K g).1 - (wstar P K' g).1) ^ 2) / 4
      ≤ mval P K' g - mval P K g := by
  obtain ⟨_, hb1, hb2, hs1, hs2, hmu, -⟩ := id hP
  exact opt_gap P hb1 hb2 hs1 hs2 hmu K hK.2.1 g (ws_opt hP hK g)
    (liftK_mono P hsub (ws_opt hP hK' g).1)

theorem gap_nonneg {P : SP} (hP : PG P) {K K' : Set (Vec d)} (hK : KG P K) (hK' : KG P K')
    (hsub : K' ⊆ K) (g : Vec d) : 0 ≤ mval P K' g - mval P K g := by
  have h := step_gap hP hK hK' hsub g
  obtain ⟨_, hb1, _, hs1, _, hmu, -⟩ := id hP
  have : 0 ≤ ((P.b - 1) * nrm P.b ((wstar P K g).2 - (wstar P K' g).2) ^ 2 +
        P.mu * (P.s - 1) * nrm P.s ((wstar P K g).1 - (wstar P K' g).1) ^ 2) / 4 := by
    have : 0 < P.b - 1 := by linarith
    have : 0 < P.s - 1 := by linarith
    positivity
  linarith

theorem range_bound {P : SP} (hP : PG P) (K : Set (Vec d)) (g : Vec d) {w w' : Vec d × Vec d}
    (hw : w ∈ liftK P K) (hw' : w' ∈ liftK P K) :
    Fobj P g w'.1 w'.2 - Fobj P g w.1 w.2 ≤ P.Rb ^ 2 + 2 * P.eta * P.R1 * supAbs g := by
  obtain ⟨_, hb1, _, hs1, _, hmu, heta, hR1, hRb, hmR⟩ := hP
  obtain ⟨_, h1, hb⟩ := hw
  obtain ⟨_, h1', hb'⟩ := hw'
  have hsg := supAbs_nonneg g
  have c1 : |dotV g w.1| ≤ P.R1 * supAbs g := by
    rw [dotV_comm]
    exact (holder_one _ _).trans (mul_le_mul_of_nonneg_right h1 hsg)
  have c2 : |dotV g w'.1| ≤ P.R1 * supAbs g := by
    rw [dotV_comm]
    exact (holder_one _ _).trans (mul_le_mul_of_nonneg_right h1' hsg)
  have n1 : nrm P.b w'.2 ^ 2 ≤ P.Rb ^ 2 :=
    pow_le_pow_left₀ (nrm_nonneg _ _) hb' 2
  have n2 : nrm P.s w'.1 ^ 2 ≤ P.R1 ^ 2 :=
    pow_le_pow_left₀ (nrm_nonneg _ _) ((nrm_anti (le_refl 1) hs1.le _).trans h1') 2
  have n3 := sq_nonneg (nrm P.b w.2)
  have n4 := sq_nonneg (nrm P.s w.1)
  have a1 := (abs_le.1 c2).1
  have a2 := (abs_le.1 c1).2
  have m2 := mul_le_mul_of_nonneg_left n2 hmu.le
  have m4 := mul_nonneg hmu.le n4
  have e1 := mul_le_mul_of_nonneg_left a1 heta.le
  have e2 := mul_le_mul_of_nonneg_left a2 heta.le
  unfold Fobj
  nlinarith

theorem coord_bound {P : SP} (hP : PG P) {K : Set (Vec d)} (hK : KG P K) (g : Vec d) (i : Fin d) :
    |(wstar P K g).1 i| ≤ P.R1 ∧ |(wstar P K g).2 i| ≤ P.Rb := by
  obtain ⟨_, h1, hb⟩ := (ws_opt hP hK g).1
  have hb1 := hP.2.1
  exact ⟨(abs_le_nrm (by norm_num) _ i).trans h1, (abs_le_nrm (by linarith) _ i).trans hb⟩

theorem nrm_diff_bound {P : SP} (hP : PG P) {K K' : Set (Vec d)} (hK : KG P K) (hK' : KG P K')
    (g : Vec d) :
    nrm 1 ((wstar P K' g).1 - (wstar P K g).1) ≤ 2 * P.R1 ∧
    nrm P.b ((wstar P K' g).2 - (wstar P K g).2) ≤ 2 * P.Rb := by
  obtain ⟨_, h1, hb⟩ := (ws_opt hP hK g).1
  obtain ⟨_, h1', hb'⟩ := (ws_opt hP hK' g).1
  have hb1 := hP.2.1
  constructor
  · rw [sub_eq_add_neg]
    refine (nrm_add_le (le_refl 1) _ _).trans ?_
    rw [nrm_neg]; linarith
  · rw [sub_eq_add_neg]
    refine (nrm_add_le hb1.le _ _).trans ?_
    rw [nrm_neg]; linarith

theorem Fobj_cont3 (P : SP) (hb1 : 1 < P.b) (hs1 : 1 < P.s) :
    Continuous (fun p : Vec d × (Vec d × Vec d) => Fobj P p.1 p.2.1 p.2.2) := by
  unfold Fobj
  have hb := (nrm_continuous (d := d) (by linarith : (0 : ℝ) < P.b))
  have hs := (nrm_continuous (d := d) (by linarith : (0 : ℝ) < P.s))
  have h1 : Continuous (fun p : Vec d × (Vec d × Vec d) => nrm P.b p.2.2) :=
    hb.comp (continuous_snd.comp continuous_snd)
  have h2 : Continuous (fun p : Vec d × (Vec d × Vec d) => nrm P.s p.2.1) :=
    hs.comp (continuous_fst.comp continuous_snd)
  have h3 : Continuous (fun p : Vec d × (Vec d × Vec d) => dotV p.1 p.2.1) := by
    unfold dotV
    exact continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).mul
        ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  exact ((h1.pow 2).div_const 2 |>.add (continuous_const.mul (h2.pow 2))).sub
    (continuous_const.mul h3)

theorem mval_cont {P : SP} (hP : PG P) {K : Set (Vec d)} (hK : KG P K) :
    Continuous (mval P K) := by
  have h := Fobj_cont3 (d := d) P hP.2.1 hP.2.2.2.1
  have e : mval P K = (fun p : Vec d × (Vec d × Vec d) => Fobj P p.1 p.2.1 p.2.2) ∘
      (fun g => (g, wstar P K g)) := rfl
  rw [e]
  exact h.comp (continuous_id.prodMk (ws_cont hP hK))

theorem dotV_update (x u : Vec d) (i : Fin d) (y t : ℝ) :
    dotV (Function.update x i y) u - dotV (Function.update x i t) u = (y - t) * u i := by
  unfold dotV
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp; ring
  · intro j _ hj; simp [Function.update_of_ne hj]
  · simp

theorem danskin {P : SP} (hP : PG P) {K : Set (Vec d)} (hK : KG P K) (x : Vec d) (i : Fin d)
    (t : ℝ) :
    HasDerivAt (fun y => mval P K (Function.update x i y))
      (-P.eta * (wstar P K (Function.update x i t)).1 i) t := by
  have heta : 0 < P.eta := hP.2.2.2.2.2.2.1
  set G : ℝ → Vec d := fun y => Function.update x i y with hG
  have hGc : Continuous G := continuous_const.update i continuous_id
  set U : ℝ → ℝ := fun y => (wstar P K (G y)).1 i with hU
  have hUc : Continuous U :=
    (continuous_apply i).comp (continuous_fst.comp ((ws_cont hP hK).comp hGc))
  have hF : ∀ y y' (w : Vec d × Vec d), Fobj P (G y) w.1 w.2 =
      Fobj P (G y') w.1 w.2 - P.eta * ((y - y') * w.1 i) := by
    intro y y' w
    have := dotV_update x w.1 i y y'
    unfold Fobj
    simp only [hG]
    rw [← this]; ring
  have h1 : ∀ y, mval P K (G y) ≤ mval P K (G t) - P.eta * ((y - t) * U t) := by
    intro y
    have := (ws_opt hP hK (G y)).2 _ (ws_opt hP hK (G t)).1
    unfold mval
    rw [hF y t (wstar P K (G t))] at this
    exact this
  have h2 : ∀ y, mval P K (G t) ≤ mval P K (G y) + P.eta * ((y - t) * U y) := by
    intro y
    have := (ws_opt hP hK (G t)).2 _ (ws_opt hP hK (G y)).1
    unfold mval
    rw [hF t y (wstar P K (G y))] at this
    simp only [hU]
    linarith
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hev := Metric.tendsto_nhds.1 (hUc.tendsto t) (c / P.eta) (div_pos hc heta)
  filter_upwards [hev] with y hy
  rw [Real.dist_eq] at hy
  have a1 := h1 y
  have a2 := h2 y
  simp only [Real.norm_eq_abs, smul_eq_mul]
  have hb : |mval P K (G y) - mval P K (G t) - (y - t) * (-P.eta * U t)| ≤
      P.eta * |y - t| * |U y - U t| := by
    rw [abs_le]
    constructor
    · have : -(P.eta * |y - t| * |U y - U t|) ≤ -(P.eta * ((y - t) * (U y - U t))) := by
        rw [neg_le_neg_iff, mul_assoc, ← abs_mul]
        exact mul_le_mul_of_nonneg_left (le_abs_self _) heta.le
      nlinarith
    · have : 0 ≤ P.eta * |y - t| * |U y - U t| := by positivity
      nlinarith
  calc |mval P K (G y) - mval P K (G t) - (y - t) * (-P.eta * U t)|
      ≤ P.eta * |y - t| * |U y - U t| := hb
    _ ≤ P.eta * |y - t| * (c / P.eta) := by
        apply mul_le_mul_of_nonneg_left hy.le (by positivity)
    _ = c * |y - t| := by field_simp

end NSI.MOV
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.MOV

open NSI

variable {d : ℕ}

noncomputable def Yd (d : ℕ) : Vec d → ℝ := Yh (Finset.univ : Finset (Fin d)) (fun i z => z i)

theorem Yd_int (hd : 0 < d) : Integrable (Yd d) (gaussian d) ∧
    ∫ z, Yd d z ∂(gaussian d) = 4 * Real.log (d * Real.sqrt 2) := by
  have hs : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have := Yh_int Finset.univ hs (fun i z => z i) (fun i _ => by
    have h := dot_exp (Pi.single i 1) (sum_single_sq i)
    simp only [dot_single] at h
    exact h)
  unfold Yd
  simpa [Finset.card_univ, Fintype.card_fin] using this

theorem Yd_ge (z : Vec d) (i : Fin d) : z i ^ 2 ≤ Yd d z :=
  Yh_ge _ (fun i z => z i) z (Finset.mem_univ i)

theorem Yd_nonneg (hd : 0 < d) (z : Vec d) : 0 ≤ Yd d z :=
  (sq_nonneg _).trans (Yd_ge z ⟨0, hd⟩)

theorem supAbs_sq_le (hd : 0 < d) (z : Vec d) : supAbs z ^ 2 ≤ Yd d z := by
  have h : supAbs z ≤ Real.sqrt (Yd d z) := by
    unfold supAbs
    exact Real.iSup_le (fun i => Real.abs_le_sqrt (Yd_ge z i)) (Real.sqrt_nonneg _)
  calc supAbs z ^ 2 ≤ Real.sqrt (Yd d z) ^ 2 := pow_le_pow_left₀ (supAbs_nonneg z) h 2
    _ = Yd d z := Real.sq_sqrt (Yd_nonneg hd z)

theorem int_dom {f g : Vec d → ℝ} (hf : Continuous f) (hg : Integrable g (gaussian d))
    (h : ∀ z, |f z| ≤ g z) : Integrable f (gaussian d) :=
  hg.mono' hf.aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact h z)

theorem gap_abs {P : SP} (hP : PG P) {K K' : Set (Vec d)} (hK : KG P K) (hK' : KG P K')
    (hsub : K' ⊆ K) (z : Vec d) :
    |mval P K' z - mval P K z| ≤ P.Rb ^ 2 + 2 * P.eta * P.R1 * supAbs z := by
  have h1 := (ws_opt hP hK z).1
  have h2 := liftK_mono P hsub (ws_opt hP hK' z).1
  rw [abs_le]
  constructor
  · have := range_bound hP K z h2 h1
    unfold mval; linarith
  · exact range_bound hP K z h1 h2

theorem gap_int {P : SP} (hd : 0 < d) (hP : PG P) {K K' : Set (Vec d)} (hK : KG P K)
    (hK' : KG P K') (hsub : K' ⊆ K) :
    Integrable (fun z => mval P K' z - mval P K z) (gaussian d) := by
  have hY := (Yd_int hd).1
  have heR : 0 ≤ P.eta * P.R1 := mul_nonneg hP.2.2.2.2.2.2.1.le hP.2.2.2.2.2.2.2.1.le
  refine int_dom ((mval_cont hP hK').sub (mval_cont hP hK))
    (((integrable_const (P.Rb ^ 2)).add ((hY.add (integrable_const 1)).const_mul (P.eta * P.R1))))
    (fun z => ?_)
  have h := gap_abs hP hK hK' hsub z
  have hs := supAbs_sq_le hd z
  have : 2 * supAbs z ≤ Yd d z + 1 := by nlinarith [sq_nonneg (supAbs z - 1)]
  have := mul_le_mul_of_nonneg_left this heR
  simp only [Pi.add_apply]
  nlinarith

theorem xgap_int {P : SP} (hd : 0 < d) (hP : PG P) {K K' : Set (Vec d)} (hK : KG P K)
    (hK' : KG P K') (hsub : K' ⊆ K) (i : Fin d) :
    Integrable (fun z => z i * (mval P K' z - mval P K z)) (gaussian d) := by
  have hY := (Yd_int hd).1
  have heR : 0 ≤ P.eta * P.R1 := mul_nonneg hP.2.2.2.2.2.2.1.le hP.2.2.2.2.2.2.2.1.le
  refine int_dom ((continuous_apply i).mul ((mval_cont hP hK').sub (mval_cont hP hK)))
    ((((hY.add (integrable_const 1)).const_mul (P.Rb ^ 2 / 2))).add
      (hY.const_mul (2 * P.eta * P.R1))) (fun z => ?_)
  have h := gap_abs hP hK hK' hsub z
  have hs := supAbs_sq_le hd z
  have hz := Yd_ge z i
  have hσ := supAbs_nonneg z
  have h1 : |z i| ≤ (Yd d z + 1) / 2 := by
    have : |z i| ^ 2 = z i ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|z i| - 1)]
  have h2 : |z i| * supAbs z ≤ Yd d z := by
    have : |z i| ^ 2 = z i ^ 2 := sq_abs _
    nlinarith [sq_nonneg (|z i| - supAbs z)]
  rw [abs_mul]
  have hR := sq_nonneg P.Rb
  calc |z i| * |mval P K' z - mval P K z| ≤ |z i| * (P.Rb ^ 2 + 2 * P.eta * P.R1 * supAbs z) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = P.Rb ^ 2 * |z i| + 2 * (P.eta * P.R1) * (|z i| * supAbs z) := by ring
    _ ≤ P.Rb ^ 2 * ((Yd d z + 1) / 2) + 2 * (P.eta * P.R1) * Yd d z := by
        gcongr
    _ = _ := by simp only [Pi.add_apply]; ring

theorem u_coord_int {P : SP} (hP : PG P) {K : Set (Vec d)} (hK : KG P K) (i : Fin d) :
    Integrable (fun z => (wstar P K z).1 i) (gaussian d) :=
  int_dom ((continuous_apply i).comp (continuous_fst.comp (ws_cont hP hK)))
    (integrable_const P.R1) (fun z => (coord_bound hP hK z i).1)

theorem v_coord_int {P : SP} (hP : PG P) {K : Set (Vec d)} (hK : KG P K) (i : Fin d) :
    Integrable (fun z => (wstar P K z).2 i) (gaussian d) :=
  int_dom ((continuous_apply i).comp (continuous_snd.comp (ws_cont hP hK)))
    (integrable_const P.Rb) (fun z => (coord_bound hP hK z i).2)

theorem u_int {P : SP} (hP : PG P) {K : Set (Vec d)} (hK : KG P K) :
    Integrable (fun z => (wstar P K z).1) (gaussian d) :=
  Integrable.of_eval (fun i => u_coord_int hP hK i)

theorem v_int {P : SP} (hP : PG P) {K : Set (Vec d)} (hK : KG P K) :
    Integrable (fun z => (wstar P K z).2) (gaussian d) :=
  Integrable.of_eval (fun i => v_coord_int hP hK i)

theorem ibp_coord {P : SP} (hd : 0 < d) (hP : PG P) {K K' : Set (Vec d)} (hK : KG P K)
    (hK' : KG P K') (hsub : K' ⊆ K) (i : Fin d) :
    ∫ z, ((wstar P K' z).1 i - (wstar P K z).1 i) ∂(gaussian d) =
      -(1 / P.eta) * ∫ z, z i * (mval P K' z - mval P K z) ∂(gaussian d) := by
  have heta : 0 < P.eta := hP.2.2.2.2.2.2.1
  have hf := gap_int hd hP hK hK' hsub
  have hxf := xgap_int hd hP hK hK' hsub i
  have hdf : Integrable (fun z => -P.eta * ((wstar P K' z).1 i - (wstar P K z).1 i))
      (gaussian d) := ((u_coord_int hP hK' i).sub (u_coord_int hP hK i)).const_mul _
  have hderiv : ∀ (x : Vec d) (t : ℝ),
      HasDerivAt (fun y => (fun z => mval P K' z - mval P K z) (Function.update x i y))
        ((fun z => -P.eta * ((wstar P K' z).1 i - (wstar P K z).1 i))
          (Function.update x i t)) t := by
    intro x t
    have := (danskin hP hK' x i t).sub (danskin hP hK x i t)
    exact this.congr_deriv (by ring)
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  have key := HighDimProb.RandomProcesses.gaussian_pi_integration_by_parts i hderiv hf hdf hxf
  have key' : ∫ z, -P.eta * ((wstar P K' z).1 i - (wstar P K z).1 i) ∂(gaussian (n + 1)) =
      ∫ z, z i * (mval P K' z - mval P K z) ∂(gaussian (n + 1)) := key
  rw [integral_const_mul] at key'
  rw [← key']
  field_simp

end NSI.MOV
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.MOV

open NSI

variable {d : ℕ}

def Setting (d H : ℕ) (P : SP) (K : ℕ → Set (Vec d)) : Prop :=
  0 < d ∧ 1 ≤ H ∧ PG P ∧ P.eta * P.R1 * Real.sqrt (L d) = P.Rb ^ 2 ∧ P.s = 1 + 1 / L d ∧
    (∀ t ≤ H, KG P (K t)) ∧ (∀ t < H, K (t + 1) ⊆ K t)

noncomputable def Dl (P : SP) (K : ℕ → Set (Vec d)) (t : ℕ) (z : Vec d) : ℝ :=
  mval P (K (t + 1)) z - mval P (K t) z

noncomputable def Sb (P : SP) (d : ℕ) (z : Vec d) : ℝ :=
  P.Rb ^ 2 + P.eta * P.R1 * (Yd d z / Real.sqrt (L d) + Real.sqrt (L d))

section

variable {H : ℕ} {P : SP} {K : ℕ → Set (Vec d)}

theorem nest0 (hS : Setting d H P K) : ∀ t ≤ H, K t ⊆ K 0 := by
  intro t
  induction t with
  | zero => intro _; exact le_refl _
  | succ n ih => intro h; exact (hS.2.2.2.2.2.2 n (by omega)).trans (ih (by omega))

theorem Dl_nonneg (hS : Setting d H P K) {t : ℕ} (ht : t < H) (z : Vec d) : 0 ≤ Dl P K t z :=
  gap_nonneg hS.2.2.1 (hS.2.2.2.2.2.1 t ht.le) (hS.2.2.2.2.2.1 (t + 1) ht)
    (hS.2.2.2.2.2.2 t ht) z

theorem Sm_le (hS : Setting d H P K) (z : Vec d) :
    ∑ t ∈ Finset.range H, Dl P K t z ≤ P.Rb ^ 2 + 2 * P.eta * P.R1 * supAbs z := by
  have e : ∑ t ∈ Finset.range H, Dl P K t z = mval P (K H) z - mval P (K 0) z :=
    Finset.sum_range_sub (fun t => mval P (K t) z) H
  rw [e]
  have hP := hS.2.2.1
  have h0 := (ws_opt hP (hS.2.2.2.2.2.1 0 (Nat.zero_le _)) z).1
  have hH := liftK_mono P (nest0 hS H le_rfl) (ws_opt hP (hS.2.2.2.2.2.1 H le_rfl) z).1
  exact range_bound hP (K 0) z h0 hH

theorem Sm_le_Sb (hS : Setting d H P K) (z : Vec d) :
    ∑ t ∈ Finset.range H, Dl P K t z ≤ Sb P d z := by
  refine (Sm_le hS z).trans ?_
  have hL : 0 < Real.sqrt (L d) := Real.sqrt_pos.2 (by have := L_pos d; linarith)
  have hsL := Real.sq_sqrt (show (0:ℝ) ≤ L d by have := L_pos d; linarith)
  have hs := supAbs_sq_le hS.1 z
  have heR : 0 ≤ P.eta * P.R1 := mul_nonneg hS.2.2.1.2.2.2.2.2.2.1.le hS.2.2.1.2.2.2.2.2.2.2.1.le
  have h2 : 2 * supAbs z ≤ Yd d z / Real.sqrt (L d) + Real.sqrt (L d) := by
    rw [div_add' _ _ _ hL.ne', le_div_iff₀ hL]
    nlinarith [sq_nonneg (supAbs z - Real.sqrt (L d))]
  have := mul_le_mul_of_nonneg_left h2 heR
  unfold Sb
  nlinarith

theorem Sb_int (hS : Setting d H P K) : Integrable (Sb P d) (gaussian d) := by
  unfold Sb
  exact (integrable_const _).add
    ((((Yd_int hS.1).1.div_const _).add (integrable_const _)).const_mul _)

theorem Sb_integral (hS : Setting d H P K) : ∫ z, Sb P d z ∂(gaussian d) ≤ 6 * P.Rb ^ 2 := by
  have hL1 := L_pos d
  have hL : 0 < Real.sqrt (L d) := Real.sqrt_pos.2 (by linarith)
  have hsL := Real.sq_sqrt (show (0:ℝ) ≤ L d by linarith)
  obtain ⟨hYi, hYv⟩ := Yd_int hS.1
  have hlog : Real.log (d * Real.sqrt 2) ≤ L d := by
    have hd : (0:ℝ) < d := by exact_mod_cast hS.1
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact log_le_L d (by positivity) (by nlinarith)
  have heR : 0 ≤ P.eta * P.R1 := mul_nonneg hS.2.2.1.2.2.2.2.2.2.1.le hS.2.2.1.2.2.2.2.2.2.2.1.le
  have e : ∫ z, Sb P d z ∂(gaussian d) =
      P.Rb ^ 2 + P.eta * P.R1 * ((∫ z, Yd d z ∂(gaussian d)) / Real.sqrt (L d) +
        Real.sqrt (L d)) := by
    unfold Sb
    rw [integral_add (f := fun _ => P.Rb ^ 2)
      (g := fun z => P.eta * P.R1 * (Yd d z / Real.sqrt (L d) + Real.sqrt (L d)))
      (integrable_const _) ((((hYi.div_const _).add (integrable_const _)).const_mul _)),
      integral_const_mul,
      integral_add (f := fun z => Yd d z / Real.sqrt (L d)) (g := fun _ => Real.sqrt (L d))
      (hYi.div_const _) (integrable_const _), integral_div]
    simp
  rw [e, hYv]
  have h1 : 4 * Real.log (d * Real.sqrt 2) / Real.sqrt (L d) ≤ 4 * Real.sqrt (L d) := by
    rw [div_le_iff₀ hL]
    nlinarith
  have := mul_le_mul_of_nonneg_left (add_le_add_right h1 (Real.sqrt (L d))) heR
  have hη := hS.2.2.2.1
  nlinarith

theorem amgm {x α : ℝ} (hα : 0 < α) : x ≤ (α * x ^ 2 + 1 / α) / 2 := by
  have key : (α * x ^ 2 + 1 / α) / 2 - x = (α * x - 1) ^ 2 / (2 * α) := by
    field_simp; ring
  have := div_nonneg (sq_nonneg (α * x - 1)) (by positivity : (0:ℝ) ≤ 2 * α)
  linarith

theorem int_amgm (x D : ℕ → Vec d → ℝ) (S : Vec d → ℝ) {c α : ℝ} (hc : 0 ≤ c) (hα : 0 < α)
    (hx : ∀ t < H, Integrable (x t) (gaussian d)) (hSi : Integrable S (gaussian d))
    (hxD : ∀ t < H, ∀ z, x t z ^ 2 ≤ c * D t z) (hS : ∀ z, ∑ t ∈ Finset.range H, D t z ≤ S z) :
    ∑ t ∈ Finset.range H, ∫ z, x t z ∂(gaussian d) ≤
      (α * c * ∫ z, S z ∂(gaussian d) + H / α) / 2 := by
  rw [← integral_finsetSum _ (fun t ht => hx t (Finset.mem_range.1 ht))]
  have hpt : ∀ z, ∑ t ∈ Finset.range H, x t z ≤ (α * c * S z + H / α) / 2 := by
    intro z
    calc ∑ t ∈ Finset.range H, x t z ≤ ∑ t ∈ Finset.range H, (α * (c * D t z) + 1 / α) / 2 := by
          refine Finset.sum_le_sum fun t ht => (amgm hα).trans ?_
          have := hxD t (Finset.mem_range.1 ht) z
          have := mul_le_mul_of_nonneg_left this hα.le
          linarith
      _ = (α * c * ∑ t ∈ Finset.range H, D t z + H / α) / 2 := by
          rw [Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul,
            Finset.sum_congr rfl (fun t _ => (mul_assoc α c (D t z)).symm)]
          ring
      _ ≤ (α * c * S z + H / α) / 2 := by
          have := mul_le_mul_of_nonneg_left (hS z) (mul_nonneg hα.le hc)
          linarith
  calc ∫ z, ∑ t ∈ Finset.range H, x t z ∂(gaussian d)
      ≤ ∫ z, (α * c * S z + H / α) / 2 ∂(gaussian d) :=
        integral_mono (integrable_finsetSum _ (fun t ht => hx t (Finset.mem_range.1 ht)))
          (((hSi.const_mul _).add (integrable_const _)).div_const _) hpt
    _ = (α * c * ∫ z, S z ∂(gaussian d) + H / α) / 2 := by
        rw [integral_div, integral_add (hSi.const_mul _) (integrable_const _), integral_const_mul]
        simp

theorem tail_pt (hS : Setting d H P K) {t : ℕ} (ht : t < H) (z : Vec d) :
    nrm P.b ((wstar P (K (t + 1)) z).2 - (wstar P (K t) z).2) ^ 2 ≤ 4 / (P.b - 1) * Dl P K t z := by
  have hP := hS.2.2.1
  have h := step_gap hP (hS.2.2.2.2.2.1 t ht.le) (hS.2.2.2.2.2.1 (t + 1) ht)
    (hS.2.2.2.2.2.2 t ht) z
  rw [← neg_sub (wstar P (K t) z).2, nrm_neg]
  have hb : 0 < P.b - 1 := by linarith [hP.2.1]
  have hs : 0 ≤ P.mu * (P.s - 1) * nrm P.s ((wstar P (K t) z).1 - (wstar P (K (t + 1)) z).1) ^ 2 := by
    have := hP.2.2.2.1; have := hP.2.2.2.2.2.1
    have : 0 ≤ P.s - 1 := by linarith
    positivity
  unfold Dl
  rw [div_mul_eq_mul_div, le_div_iff₀ hb]
  linarith

theorem head1_pt (hS : Setting d H P K) {t : ℕ} (ht : t < H) (z : Vec d) :
    nrm 1 ((wstar P (K (t + 1)) z).1 - (wstar P (K t) z).1) ^ 2 ≤
      36 * L d / P.mu * Dl P K t z := by
  have hP := hS.2.2.1
  have h := step_gap hP (hS.2.2.2.2.2.1 t ht.le) (hS.2.2.2.2.2.1 (t + 1) ht)
    (hS.2.2.2.2.2.2 t ht) z
  rw [← neg_sub (wstar P (K t) z).1, nrm_neg]
  set x := (wstar P (K t) z).1 - (wstar P (K (t + 1)) z).1
  have hmu := hP.2.2.2.2.2.1
  have hb : 0 ≤ (P.b - 1) * nrm P.b ((wstar P (K t) z).2 - (wstar P (K (t + 1)) z).2) ^ 2 := by
    have : 0 < P.b - 1 := by linarith [hP.2.1]
    positivity
  have hL := L_pos d
  have hsL : P.s - 1 = 1 / L d := by rw [hS.2.2.2.2.1]; ring
  have hcard := nrm_le_card (d := d) (le_refl (1 : ℝ)) hP.2.2.2.1.le x
  rw [hS.2.2.2.2.1] at hcard
  have h3 := card_fac (d := d) hS.1
  have hn := nrm_nonneg P.s x
  have hn1 := nrm_nonneg 1 x
  rw [← hS.2.2.2.2.1] at hcard h3
  have hx3 : nrm 1 x ≤ 3 * nrm P.s x :=
    hcard.trans (mul_le_mul_of_nonneg_right h3 hn)
  have hx9 : nrm 1 x ^ 2 ≤ 9 * nrm P.s x ^ 2 := by nlinarith
  rw [hsL] at h
  have h4 : P.mu * nrm P.s x ^ 2 ≤ 4 * L d * Dl P K t z := by
    unfold Dl
    have : P.mu * (1 / L d) * nrm P.s x ^ 2 ≤ 4 * (mval P (K (t + 1)) z - mval P (K t) z) := by
      linarith
    have e : P.mu * nrm P.s x ^ 2 = L d * (P.mu * (1 / L d) * nrm P.s x ^ 2) := by
      field_simp
    rw [e]
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hmu]
  nlinarith

theorem tail_bound (hS : Setting d H P K) :
    ∑ t ∈ Finset.range H, nrm P.b (∫ z, ((wstar P (K (t + 1)) z).2 - (wstar P (K t) z).2)
      ∂(gaussian d)) ≤ (12 / (P.b - 1) + 1 / 2) * (P.Rb * Real.sqrt H) := by
  have hP := hS.2.2.1
  have hb1 : 1 < P.b := hP.2.1
  have hRb : 0 < P.Rb := hP.2.2.2.2.2.2.2.2.1
  have hKt : ∀ t < H, KG P (K t) ∧ KG P (K (t + 1)) := fun t ht =>
    ⟨hS.2.2.2.2.2.1 t ht.le, hS.2.2.2.2.2.1 (t + 1) ht⟩
  have hgi : ∀ t < H, Integrable (fun z => nrm P.b ((wstar P (K (t + 1)) z).2 -
      (wstar P (K t) z).2)) (gaussian d) := by
    intro t ht
    refine int_dom ((nrm_continuous (by linarith)).comp
      ((continuous_snd.comp (ws_cont hP (hKt t ht).2)).sub
        (continuous_snd.comp (ws_cont hP (hKt t ht).1)))) (integrable_const (2 * P.Rb))
      (fun z => ?_)
    rw [abs_of_nonneg (nrm_nonneg _ _)]
    exact (nrm_diff_bound hP (hKt t ht).1 (hKt t ht).2 z).2
  have hsH : 0 < Real.sqrt H := Real.sqrt_pos.2 (by exact_mod_cast hS.2.1)
  set α := Real.sqrt H / P.Rb with hα
  have hα0 : 0 < α := div_pos hsH hRb
  have hc : 0 ≤ 4 / (P.b - 1) := div_nonneg (by norm_num) (by linarith)
  have hmain := int_amgm (H := H)
    (fun t z => nrm P.b ((wstar P (K (t + 1)) z).2 - (wstar P (K t) z).2)) (Dl P K) (Sb P d)
    hc hα0 hgi (Sb_int hS) (fun t ht z => tail_pt hS ht z) (Sm_le_Sb hS)
  have hSbi := Sb_integral hS
  calc ∑ t ∈ Finset.range H, nrm P.b (∫ z, ((wstar P (K (t + 1)) z).2 - (wstar P (K t) z).2)
        ∂(gaussian d))
      ≤ ∑ t ∈ Finset.range H, ∫ z, nrm P.b ((wstar P (K (t + 1)) z).2 - (wstar P (K t) z).2)
          ∂(gaussian d) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have ht' := Finset.mem_range.1 ht
        exact jensen_nrm hb1.le ((v_int hP (hKt t ht').2).sub (v_int hP (hKt t ht').1))
          (hgi t ht')
    _ ≤ (α * (4 / (P.b - 1)) * ∫ z, Sb P d z ∂(gaussian d) + H / α) / 2 := hmain
    _ ≤ (α * (4 / (P.b - 1)) * (6 * P.Rb ^ 2) + H / α) / 2 := by
        have := mul_le_mul_of_nonneg_left hSbi (mul_nonneg hα0.le hc)
        linarith
    _ = (12 / (P.b - 1) + 1 / 2) * (P.Rb * Real.sqrt H) := by
        have hH : (H : ℝ) = Real.sqrt H ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
        have hb0 : P.b - 1 ≠ 0 := by linarith
        rw [hα, hH, Real.sqrt_sq hsH.le]
        field_simp
        ring

theorem head1_bound (hS : Setting d H P K) :
    ∑ t ∈ Finset.range H, nrm 1 (∫ z, ((wstar P (K (t + 1)) z).1 - (wstar P (K t) z).1)
      ∂(gaussian d)) ≤ 109 * (P.R1 * Real.sqrt H * Real.sqrt (L d)) := by
  have hP := hS.2.2.1
  have hmu : 0 < P.mu := hP.2.2.2.2.2.1
  have hR1 : 0 < P.R1 := hP.2.2.2.2.2.2.2.1
  have hmR : P.mu * P.R1 ^ 2 = P.Rb ^ 2 := hP.2.2.2.2.2.2.2.2.2
  have hKt : ∀ t < H, KG P (K t) ∧ KG P (K (t + 1)) := fun t ht =>
    ⟨hS.2.2.2.2.2.1 t ht.le, hS.2.2.2.2.2.1 (t + 1) ht⟩
  have hgi : ∀ t < H, Integrable (fun z => nrm 1 ((wstar P (K (t + 1)) z).1 -
      (wstar P (K t) z).1)) (gaussian d) := by
    intro t ht
    refine int_dom ((nrm_continuous (by norm_num)).comp
      ((continuous_fst.comp (ws_cont hP (hKt t ht).2)).sub
        (continuous_fst.comp (ws_cont hP (hKt t ht).1)))) (integrable_const (2 * P.R1))
      (fun z => ?_)
    rw [abs_of_nonneg (nrm_nonneg _ _)]
    exact (nrm_diff_bound hP (hKt t ht).1 (hKt t ht).2 z).1
  have hsH : 0 < Real.sqrt H := Real.sqrt_pos.2 (by exact_mod_cast hS.2.1)
  have hL1 := L_pos d
  have hsL : 0 < Real.sqrt (L d) := Real.sqrt_pos.2 (by linarith)
  set α := Real.sqrt H / (P.R1 * Real.sqrt (L d)) with hα
  have hα0 : 0 < α := div_pos hsH (mul_pos hR1 hsL)
  have hc : 0 ≤ 36 * L d / P.mu := div_nonneg (by linarith) hmu.le
  have hmain := int_amgm (H := H)
    (fun t z => nrm 1 ((wstar P (K (t + 1)) z).1 - (wstar P (K t) z).1)) (Dl P K) (Sb P d)
    hc hα0 hgi (Sb_int hS) (fun t ht z => head1_pt hS ht z) (Sm_le_Sb hS)
  have hSbi := Sb_integral hS
  calc ∑ t ∈ Finset.range H, nrm 1 (∫ z, ((wstar P (K (t + 1)) z).1 - (wstar P (K t) z).1)
        ∂(gaussian d))
      ≤ ∑ t ∈ Finset.range H, ∫ z, nrm 1 ((wstar P (K (t + 1)) z).1 - (wstar P (K t) z).1)
          ∂(gaussian d) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have ht' := Finset.mem_range.1 ht
        exact jensen_nrm le_rfl ((u_int hP (hKt t ht').2).sub (u_int hP (hKt t ht').1))
          (hgi t ht')
    _ ≤ (α * (36 * L d / P.mu) * ∫ z, Sb P d z ∂(gaussian d) + H / α) / 2 := hmain
    _ ≤ (α * (36 * L d / P.mu) * (6 * P.Rb ^ 2) + H / α) / 2 := by
        have := mul_le_mul_of_nonneg_left hSbi (mul_nonneg hα0.le hc)
        linarith
    _ = (217 / 2) * (P.R1 * Real.sqrt H * Real.sqrt (L d)) := by
        have hH : (H : ℝ) = Real.sqrt H ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
        have hL : (L d : ℝ) = Real.sqrt (L d) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        rw [hα, ← hmR, hH, hL, Real.sqrt_sq hsH.le, Real.sqrt_sq hsL.le]
        field_simp
        ring
    _ ≤ 109 * (P.R1 * Real.sqrt H * Real.sqrt (L d)) := by
        have : 0 ≤ P.R1 * Real.sqrt H * Real.sqrt (L d) := by positivity
        linarith

end

end NSI.MOV
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.MOV

open NSI

variable {d : ℕ}

theorem head2_step {P : SP} (hd : 0 < d) (hP : PG P) {K K' : Set (Vec d)} (hK : KG P K)
    (hK' : KG P K') (hsub : K' ⊆ K) (a : Vec d) :
    Integrable (fun z => dotV a z * (mval P K' z - mval P K z)) (gaussian d) ∧
    dotV a (∫ z, ((wstar P K' z).1 - (wstar P K z).1) ∂(gaussian d)) =
      -(1 / P.eta) * ∫ z, dotV a z * (mval P K' z - mval P K z) ∂(gaussian d) := by
  have hi : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun z => a i * (z i * (mval P K' z - mval P K z))) (gaussian d) :=
    fun i _ => (xgap_int hd hP hK hK' hsub i).const_mul _
  have e : (fun z => dotV a z * (mval P K' z - mval P K z)) =
      fun z => ∑ i, a i * (z i * (mval P K' z - mval P K z)) := by
    ext z; unfold dotV; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨by rw [e]; exact integrable_finsetSum _ hi, ?_⟩
  rw [e, integral_finsetSum _ hi, Finset.mul_sum]
  unfold dotV
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_integral (f := fun z => (wstar P K' z).1 - (wstar P K z).1)
    (fun j => by exact (u_coord_int hP hK' j).sub (u_coord_int hP hK j))]
  simp only [Pi.sub_apply]
  rw [ibp_coord hd hP hK hK' hsub i, integral_const_mul]
  ring

theorem pt32 {H : ℕ} (Xs D : ℕ → ℝ) {M σ YH Yd Rb2 eR κ γ : ℝ} (hM : 0 ≤ M)
    (hκ : 0 < κ) (hγ : 0 < γ) (heR : 0 ≤ eR) (hR : 0 ≤ Rb2)
    (hD : ∀ t < H, 0 ≤ D t) (hX : ∀ t < H, |Xs t| ≤ M) (hS : ∑ t ∈ Finset.range H, D t ≤ Rb2 + 2 * eR * σ)
    (hMY : M ^ 2 = YH) (hσY : σ ^ 2 ≤ Yd) :
    ∑ t ∈ Finset.range H, |Xs t * D t| ≤ Rb2 * (YH / κ + κ) / 2 + eR * (γ * Yd + YH / γ) := by
  have h1 : ∑ t ∈ Finset.range H, |Xs t * D t| ≤ M * ∑ t ∈ Finset.range H, D t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have ht' := Finset.mem_range.1 ht
    rw [abs_mul, abs_of_nonneg (hD t ht')]
    exact mul_le_mul_of_nonneg_right (hX t ht') (hD t ht')
  have h2 : M ≤ (YH / κ + κ) / 2 := by
    rw [← hMY, div_add' _ _ _ hκ.ne', div_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (M - κ)]
  have h3 : 2 * (σ * M) ≤ γ * Yd + YH / γ := by
    have : 2 * (σ * M) ≤ γ * σ ^ 2 + M ^ 2 / γ := by
      rw [← sub_nonneg]
      have e : γ * σ ^ 2 + M ^ 2 / γ - 2 * (σ * M) = (γ * σ - M) ^ 2 / γ := by
        field_simp; ring
      rw [e]; positivity
    rw [← hMY]
    nlinarith
  calc ∑ t ∈ Finset.range H, |Xs t * D t| ≤ M * ∑ t ∈ Finset.range H, D t := h1
    _ ≤ M * (Rb2 + 2 * eR * σ) := mul_le_mul_of_nonneg_left hS hM
    _ = Rb2 * M + eR * (2 * (σ * M)) := by ring
    _ ≤ Rb2 * ((YH / κ + κ) / 2) + eR * (γ * Yd + YH / γ) := by
        gcongr
    _ = _ := by ring

theorem head2_bound {H : ℕ} {P : SP} {K : ℕ → Set (Vec d)} (hS : Setting d H P K) :
    ∑ t ∈ Finset.range H, nrm 2 (∫ z, ((wstar P (K (t + 1)) z).1 - (wstar P (K t) z).1)
      ∂(gaussian d)) ≤ 11 * (P.R1 * Real.sqrt (L d) * Real.sqrt (Real.log (2 * H))) := by
  have hd := hS.1
  have hP := hS.2.2.1
  have heta : 0 < P.eta := hP.2.2.2.2.2.2.1
  have hR1 : 0 < P.R1 := hP.2.2.2.2.2.2.2.1
  have hηR := hS.2.2.2.1
  have hKt : ∀ t < H, KG P (K t) ∧ KG P (K (t + 1)) := fun t ht =>
    ⟨hS.2.2.2.2.2.1 t ht.le, hS.2.2.2.2.2.1 (t + 1) ht⟩
  have hHn : 1 ≤ H := hS.2.1
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hS.2.1
  set ℓ := Real.log (2 * H) with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by linarith)
  have hL1 := L_pos d
  have hsL : 0 < Real.sqrt (L d) := Real.sqrt_pos.2 (by linarith)
  have hsl : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 hℓ0
  choose a ha using fun t => exists_unit hd
    (∫ z, ((wstar P (K (t + 1)) z).1 - (wstar P (K t) z).1) ∂(gaussian d))
  have hstep := fun t (ht : t < H) =>
    head2_step hd hP (hKt t ht).1 (hKt t ht).2 (hS.2.2.2.2.2.2 t ht) (a t)
  set F : ℕ → Vec d → ℝ := fun t z => dotV (a t) z * Dl P K t z with hF
  have hFi : ∀ t < H, Integrable (F t) (gaussian d) := fun t ht => (hstep t ht).1

  have hper : ∀ t < H, nrm 2 (∫ z, ((wstar P (K (t + 1)) z).1 - (wstar P (K t) z).1)
      ∂(gaussian d)) ≤ (1 / P.eta) * ∫ z, |F t z| ∂(gaussian d) := by
    intro t ht
    rw [← (ha t).2, (hstep t ht).2]
    have h1 : -(∫ z, F t z ∂(gaussian d)) ≤ ∫ z, |F t z| ∂(gaussian d) :=
      (neg_le_abs _).trans (abs_integral_le_integral_abs)
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 1 / P.eta)
    simp only [hF, Dl] at this ⊢
    linarith

  have hs : (Finset.range H).Nonempty := ⟨0, Finset.mem_range.2 (by omega)⟩
  set YH := Yh (Finset.range H) (fun t z => dotV (a t) z) with hYH
  obtain ⟨hYHi, hYHv⟩ := Yh_int (Finset.range H) hs (fun t z => dotV (a t) z)
    (fun t _ => dot_exp (a t) (ha t).1)
  rw [Finset.card_range] at hYHv
  obtain ⟨hYdi, hYdv⟩ := Yd_int hd
  set κ := Real.sqrt ℓ
  set γ := Real.sqrt ℓ / Real.sqrt (L d)
  have hγ : 0 < γ := div_pos hsl hsL
  set G : Vec d → ℝ := fun z => P.Rb ^ 2 * (YH z / κ + κ) / 2 +
    P.eta * P.R1 * (γ * Yd d z + YH z / γ) with hG
  have hGi : Integrable G (gaussian d) :=
    ((((hYHi.div_const _).add (integrable_const _)).const_mul _).div_const _).add
      ((((hYdi.const_mul _).add (hYHi.div_const _))).const_mul _)
  have hpt : ∀ z, ∑ t ∈ Finset.range H, |F t z| ≤ G z := by
    intro z
    have hYH0 : 0 ≤ YH z := (sq_nonneg _).trans (Yh_ge _ (fun t z => dotV (a t) z) z
      (Finset.mem_range.2 (by omega : 0 < H)))
    exact pt32 (fun t => dotV (a t) z) (fun t => Dl P K t z) (Real.sqrt_nonneg _) hsl hγ
      (mul_nonneg heta.le hR1.le) (sq_nonneg _) (fun t ht => Dl_nonneg hS ht z)
      (fun t ht => Real.abs_le_sqrt (Yh_ge _ (fun t z => dotV (a t) z) z
        (Finset.mem_range.2 ht)))
      (by have := Sm_le hS z; linarith) (Real.sq_sqrt hYH0) (supAbs_sq_le hd z)
  have hGint : ∫ z, G z ∂(gaussian d) = P.Rb ^ 2 * ((∫ z, YH z ∂(gaussian d)) / κ + κ) / 2 +
      P.eta * P.R1 * (γ * (∫ z, Yd d z ∂(gaussian d)) + (∫ z, YH z ∂(gaussian d)) / γ) := by
    rw [hG, integral_add (f := fun z => P.Rb ^ 2 * (YH z / κ + κ) / 2)
      (g := fun z => P.eta * P.R1 * (γ * Yd d z + YH z / γ))
      ((((hYHi.div_const _).add (integrable_const _)).const_mul _).div_const _)
      ((((hYdi.const_mul _).add (hYHi.div_const _))).const_mul _),
      integral_div, integral_const_mul, integral_const_mul,
      integral_add (f := fun z => YH z / κ) (g := fun _ => κ) (hYHi.div_const _)
        (integrable_const _),
      integral_add (f := fun z => γ * Yd d z) (g := fun z => YH z / γ) (hYdi.const_mul _)
        (hYHi.div_const _), integral_div, integral_div, integral_const_mul]
    simp
  have hlogH : 4 * Real.log (H * Real.sqrt 2) ≤ 4 * ℓ := by
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have : Real.log (H * Real.sqrt 2) ≤ ℓ :=
      Real.log_le_log (by positivity) (by nlinarith)
    linarith
  have hlogd : 4 * Real.log (d * Real.sqrt 2) ≤ 4 * L d := by
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have h2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have := log_le_L d (by positivity : (0:ℝ) < d * Real.sqrt 2) (by nlinarith)
    linarith
  calc ∑ t ∈ Finset.range H, nrm 2 (∫ z, ((wstar P (K (t + 1)) z).1 - (wstar P (K t) z).1)
        ∂(gaussian d))
      ≤ ∑ t ∈ Finset.range H, (1 / P.eta) * ∫ z, |F t z| ∂(gaussian d) :=
        Finset.sum_le_sum fun t ht => hper t (Finset.mem_range.1 ht)
    _ = (1 / P.eta) * ∫ z, ∑ t ∈ Finset.range H, |F t z| ∂(gaussian d) := by
        rw [← Finset.mul_sum, integral_finsetSum _ (fun t ht => (hFi t
          (Finset.mem_range.1 ht)).abs)]
    _ ≤ (1 / P.eta) * ∫ z, G z ∂(gaussian d) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact integral_mono (integrable_finsetSum _ (fun t ht => (hFi t
          (Finset.mem_range.1 ht)).abs)) hGi hpt
    _ ≤ (1 / P.eta) * (P.Rb ^ 2 * (4 * ℓ / κ + κ) / 2 +
          P.eta * P.R1 * (γ * (4 * L d) + 4 * ℓ / γ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hGint, hYHv, hYdv]
        have hR2 : 0 ≤ P.Rb ^ 2 := sq_nonneg _
        have heR : 0 ≤ P.eta * P.R1 := mul_nonneg heta.le hR1.le
        have a1 : 4 * Real.log (H * Real.sqrt 2) / κ ≤ 4 * ℓ / κ :=
          div_le_div_of_nonneg_right hlogH hsl.le
        have a2 : 4 * Real.log (H * Real.sqrt 2) / γ ≤ 4 * ℓ / γ :=
          div_le_div_of_nonneg_right hlogH hγ.le
        have a3 : γ * (4 * Real.log (d * Real.sqrt 2)) ≤ γ * (4 * L d) :=
          mul_le_mul_of_nonneg_left hlogd hγ.le
        have b1 := mul_le_mul_of_nonneg_left (add_le_add_right a1 κ) hR2
        have b2 := mul_le_mul_of_nonneg_left (add_le_add a3 a2) heR
        linarith
    _ = (21 / 2) * (P.R1 * Real.sqrt (L d) * Real.sqrt ℓ) := by
        rw [← hηR]
        have hl : ℓ = κ ^ 2 := (Real.sq_sqrt hℓ0.le).symm
        have hL : (L d : ℝ) = Real.sqrt (L d) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        simp only [γ]
        rw [hl, hL, Real.sqrt_sq hsl.le, Real.sqrt_sq hsL.le]
        field_simp
        ring
    _ ≤ 11 * (P.R1 * Real.sqrt (L d) * Real.sqrt ℓ) := by
        have : 0 ≤ P.R1 * Real.sqrt (L d) * Real.sqrt ℓ := by positivity
        linarith

end NSI.MOV
end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
open NondualStable.Optimization

namespace NSI.MOV

open NSI

variable {d : ℕ}

theorem setting_of {H : ℕ} (hd : 0 < d) (hH : 1 ≤ H) {P : SP} (hL : LiftOK P d H)
    {K : ℕ → Set (Vec d)}
    (hK : ∀ t ≤ H, (K t).Nonempty ∧ IsCompact (K t) ∧ Convex ℝ (K t) ∧ K t ⊆ Ba P.a)
    (hn : ∀ t < H, K (t + 1) ⊆ K t) : Setting d H P K := by
  have hL' := hL
  obtain ⟨ha, _, hb2, hb1, hs, hR1, hRb, hmu, heta, _⟩ := hL'
  have hHp : (0 : ℝ) < H := by exact_mod_cast hH
  have hR1p : 0 < P.R1 := by rw [hR1]; exact Real.rpow_pos_of_pos hHp _
  have hRbp : 0 < P.Rb := by rw [hRb]; exact Real.rpow_pos_of_pos hHp _
  have hL1 := L_pos d
  have hsL : 0 < Real.sqrt (L d) := Real.sqrt_pos.2 (by linarith)
  have hLi : 0 < 1 / L d := by positivity
  have hLi1 : 1 / L d ≤ 1 := by rw [div_le_one (by linarith)]; exact hL1
  refine ⟨hd, hH, ⟨ha, hb1, hb2, by rw [hs]; linarith, by rw [hs]; linarith,
    by rw [hmu]; exact div_pos (pow_pos hRbp 2) (pow_pos hR1p 2),
    by rw [heta]; exact div_pos (pow_pos hRbp 2) (mul_pos hR1p hsL), hR1p, hRbp,
    by rw [hmu]; field_simp⟩, by rw [heta]; field_simp, hs, fun t ht => ?_, hn⟩
  obtain ⟨hne, hc, hcv, hBa⟩ := hK t ht
  refine ⟨hc, hcv, ?_⟩
  obtain ⟨y, hy⟩ := hne
  obtain ⟨h1, h2⟩ := head_tail_lift P d H hH hL y (hBa hy)
  refine ⟨((fun i => if P.thr < |y i| then y i else 0),
    y - fun i => if P.thr < |y i| then y i else 0), ?_, h1, h2⟩
  simp only [add_sub_cancel]
  exact hy

theorem rpow_alg {b c H ℓ : ℝ} (hc : 0 < c) (hH : 0 ≤ H) (hℓ : 0 ≤ ℓ) :
    (c * Real.sqrt H) ^ (2 / b - 1) * (c * Real.sqrt ℓ) ^ (1 - (2 / b - 1)) =
      c * (H ^ (1 / b - 1 / 2) * ℓ ^ (1 - 1 / b)) := by
  rw [Real.mul_rpow hc.le (Real.sqrt_nonneg _), Real.mul_rpow hc.le (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hH, ← Real.rpow_mul hℓ]
  have e1 : c ^ (2 / b - 1) * c ^ (1 - (2 / b - 1)) = c := by
    rw [← Real.rpow_add hc]; norm_num
  have e2 : 1 / 2 * (2 / b - 1) = 1 / b - 1 / 2 := by ring
  have e3 : 1 / 2 * (1 - (2 / b - 1)) = 1 - 1 / b := by ring
  rw [e2, e3]
  calc c ^ (2 / b - 1) * H ^ (1 / b - 1 / 2) * (c ^ (1 - (2 / b - 1)) * ℓ ^ (1 - 1 / b))
      = (c ^ (2 / b - 1) * c ^ (1 - (2 / b - 1))) * (H ^ (1 / b - 1 / 2) * ℓ ^ (1 - 1 / b)) := by
        ring
    _ = _ := by rw [e1]

end NSI.MOV

namespace NSI

open NSI.MOV

variable {d : ℕ}

theorem movement_thm (β : ℝ) (hβ : 0 < β) : ∃ Cm : ℝ, 0 < Cm ∧ MovBound β Cm := by
  refine ⟨12 / β + 110, by positivity, ?_⟩
  intro d H hd hH P hL hbβ K hK hn
  have hS := setting_of hd hH hL hK hn
  have hP := hS.2.2.1
  obtain ⟨ha, _, hb2, hb1, _, hR1, hRb, _, _, _⟩ := hL
  have hR1p : 0 < P.R1 := hP.2.2.2.2.2.2.2.1
  have hHp : (0 : ℝ) < H := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hL1 := L_pos d
  have hsL : 0 < Real.sqrt (L d) := Real.sqrt_pos.2 (by linarith)
  set ℓ := Real.log (2 * (H : ℝ)) with hℓ
  have hℓ0 : 0 < ℓ := Real.log_pos (by linarith)
  have hKt : ∀ t < H, KG P (K t) ∧ KG P (K (t + 1)) := fun t ht =>
    ⟨hS.2.2.2.2.2.1 t ht.le, hS.2.2.2.2.2.1 (t + 1) ht⟩
  set Q := (H : ℝ) ^ (1 / P.b - 1 / P.a + 1 / 2) with hQ
  have hQ0 : 0 ≤ Q := Real.rpow_nonneg hHp.le _
  have hQ1 : P.Rb * Real.sqrt H = Q := by
    rw [hRb, Real.sqrt_eq_rpow, ← Real.rpow_add hHp]
  have hQ2 : P.R1 * (H : ℝ) ^ (1 / P.b - 1 / 2) = Q := by
    rw [hR1, ← Real.rpow_add hHp, hQ]; congr 1; ring

  set U : ℕ → Vec d := fun t =>
    ∫ z, ((wstar P (K (t + 1)) z).1 - (wstar P (K t) z).1) ∂(gaussian d) with hU
  set V : ℕ → Vec d := fun t =>
    ∫ z, ((wstar P (K (t + 1)) z).2 - (wstar P (K t) z).2) ∂(gaussian d) with hV
  have hsplit : ∀ t < H, cK P (K (t + 1)) - cK P (K t) = U t + V t := by
    intro t ht
    have hc : ∀ s ≤ H, cK P (K s) = (∫ z, (wstar P (K s) z).1 ∂(gaussian d)) +
        ∫ z, (wstar P (K s) z).2 ∂(gaussian d) := by
      intro s hs
      unfold cK xstar
      exact integral_add (u_int hP (hS.2.2.2.2.2.1 s hs)) (v_int hP (hS.2.2.2.2.2.1 s hs))
    rw [hc (t + 1) ht, hc t ht.le, hU, hV]
    simp only
    rw [integral_sub (u_int hP (hKt t ht).2) (u_int hP (hKt t ht).1),
      integral_sub (v_int hP (hKt t ht).2) (v_int hP (hKt t ht).1)]
    abel
  have hb1' : (1 : ℝ) ≤ P.b := hb1.le
  have step1 : ∑ t ∈ Finset.range H, nrm P.b (cK P (K (t + 1)) - cK P (K t)) ≤
      ∑ t ∈ Finset.range H, nrm P.b (U t) + ∑ t ∈ Finset.range H, nrm P.b (V t) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    rw [hsplit t (Finset.mem_range.1 ht)]
    exact nrm_add_le hb1' _ _

  have htail : ∑ t ∈ Finset.range H, nrm P.b (V t) ≤ (12 / β + 1 / 2) * Q := by
    have h := tail_bound hS
    rw [hQ1] at h
    have : 12 / (P.b - 1) ≤ 12 / β :=
      div_le_div_of_nonneg_left (by norm_num) hβ (by linarith)
    have := mul_le_mul_of_nonneg_right this hQ0
    linarith

  set θ := 2 / P.b - 1 with hθ
  have hθ0 : 0 ≤ θ := by
    rw [hθ, sub_nonneg, le_div_iff₀ (by linarith)]; linarith
  have hθ1 : θ < 1 := by
    rw [hθ, sub_lt_iff_lt_add, div_lt_iff₀ (by linarith)]; linarith
  set c := 109 * (P.R1 * Real.sqrt (L d)) with hc
  have hc0 : 0 < c := by positivity
  have hX : ∑ t ∈ Finset.range H, nrm 1 (U t) ≤ c * Real.sqrt H := by
    have h := head1_bound hS
    have e : 109 * (P.R1 * Real.sqrt H * Real.sqrt (L d)) = c * Real.sqrt H := by
      rw [hc]; ring
    rw [e] at h; exact h
  have hY : ∑ t ∈ Finset.range H, nrm 2 (U t) ≤ c * Real.sqrt ℓ := by
    have h := head2_bound hS
    have : 11 * (P.R1 * Real.sqrt (L d) * Real.sqrt ℓ) ≤ c * Real.sqrt ℓ := by
      rw [hc]
      have : 0 ≤ P.R1 * Real.sqrt (L d) * Real.sqrt ℓ := by positivity
      nlinarith
    exact h.trans this
  have hhead : ∑ t ∈ Finset.range H, nrm P.b (U t) ≤
      109 * (Real.sqrt (L d) * ℓ ^ (1 - 1 / P.b)) * Q := by
    calc ∑ t ∈ Finset.range H, nrm P.b (U t)
        ≤ ∑ t ∈ Finset.range H, nrm 1 (U t) ^ θ * nrm 2 (U t) ^ (1 - θ) := by
          refine Finset.sum_le_sum fun t _ => ?_
          have h := interp hb1 hb2 (U t)
          have e : 2 - 2 / P.b = 1 - θ := by rw [hθ]; ring
          rw [e] at h; exact h
      _ ≤ (c * Real.sqrt H) ^ θ * (c * Real.sqrt ℓ) ^ (1 - θ) :=
          holder_sum _ hθ0 hθ1 _ _ (fun t _ => nrm_nonneg _ _) (fun t _ => nrm_nonneg _ _)
            (by positivity) (by positivity) hX hY
      _ = c * ((H : ℝ) ^ (1 / P.b - 1 / 2) * ℓ ^ (1 - 1 / P.b)) :=
          rpow_alg hc0 hHp.le hℓ0.le
      _ = 109 * (Real.sqrt (L d) * ℓ ^ (1 - 1 / P.b)) * Q := by
          rw [← hQ2, hc]; ring
  have hW : 0 ≤ Real.sqrt (L d) * ℓ ^ (1 - 1 / P.b) :=
    mul_nonneg hsL.le (Real.rpow_nonneg hℓ0.le _)
  have hβ' : 0 ≤ 12 / β := by positivity
  calc ∑ t ∈ Finset.range H, nrm P.b (cK P (K (t + 1)) - cK P (K t))
      ≤ ∑ t ∈ Finset.range H, nrm P.b (U t) + ∑ t ∈ Finset.range H, nrm P.b (V t) := step1
    _ ≤ 109 * (Real.sqrt (L d) * ℓ ^ (1 - 1 / P.b)) * Q + (12 / β + 1 / 2) * Q :=
        add_le_add hhead htail
    _ ≤ (12 / β + 110) * Q * (1 + Real.sqrt (L d) * ℓ ^ (1 - 1 / P.b)) := by
        nlinarith [mul_nonneg hQ0 hW, mul_nonneg (mul_nonneg hβ' hQ0) hW]

end NSI
end


