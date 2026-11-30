-- Prove2me | solution 1 for Solve538Fourier.verified_uniform_margin_exact
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T08:10:32.381294+00:00
-- url     : https://prove2.me/submissions/05764e4c-31de-4130-9da5-e48499f0662d

import Definitions.hex_bc.hex_c7.Def_Solve538FourierMarginModel
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section

open Complex
noncomputable section
namespace Solve538Fourier





lemma overlap_summand (b a q : ℂ) (n : ℕ) :
    star (coherent b n) * q ^ n * coherent a n =
      (normal b * normal a) * ((star b * q * a) ^ n / (n.factorial : ℂ)) := by
  change (starRingEnd ℂ) (coherent b n) * q ^ n * coherent a n =
    (normal b * normal a) * (((starRingEnd ℂ) b * q * a) ^ n / (n.factorial : ℂ))
  have hs : ((Real.sqrt (n.factorial : ℝ) : ℝ) : ℂ) *
      (Real.sqrt (n.factorial : ℝ) : ℂ) = (n.factorial : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (show 0 ≤ (n.factorial : ℝ) by positivity)
  simp only [coherent, normal, map_div₀, map_mul, map_pow, Complex.conj_ofReal, mul_pow]
  rw [div_mul_eq_mul_div, div_mul_div_comm, hs]
  ring

theorem oneMode_overlap (b a q : ℂ) :
    HasSum (fun n : ℕ => star (coherent b n) * q ^ n * coherent a n)
      (normal b * normal a * Complex.exp (star b * q * a)) := by
  simp only [overlap_summand, Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp (star b * q * a)).mul_left (normal b * normal a)

lemma overlap_norm_summable (b a q : ℂ) :
    Summable (fun n : ℕ => ‖star (coherent b n) * q ^ n * coherent a n‖) := by
  simp only [overlap_summand, norm_mul]
  simpa only [norm_mul] using
    (NormedSpace.norm_expSeries_div_summable (star b * q * a)).mul_left ‖normal b * normal a‖




























end Solve538Fourier

end
end

section

open Complex BigOperators
noncomputable section
namespace Solve538Fourier





theorem factors_nonneg (f : ℕ → ℕ → ℝ) (hf : ∀ i k, 0 ≤ f i k) :
    ∀ (N : ℕ) (k : Occupations N), 0 ≤ factors f N k
  | 0, _ => zero_le_one
  | N + 1, k => mul_nonneg (factors_nonneg f hf N k.1) (hf _ _)

theorem summable_factors_nonneg (f : ℕ → ℕ → ℝ) (hf : ∀ i k, 0 ≤ f i k)
    (hs : ∀ i, Summable (f i)) (N : ℕ) : Summable (factors f N) := by
  induction N with
  | zero => exact (hasSum_fintype (fun _ : PUnit => (1 : ℝ))).summable
  | succ N ih =>
      exact ih.mul_of_nonneg (hs (N + 1)) (factors_nonneg f hf _) (hf _)

theorem norm_factors (f : ℕ → ℕ → ℂ) :
    ∀ (N : ℕ) (k : Occupations N), ‖factors f N k‖ = factors (fun i n => ‖f i n‖) N k
  | 0, _ => norm_one
  | N + 1, k => by
      change ‖factors f N k.1 * f (N + 1) k.2‖ =
        factors (fun i n => ‖f i n‖) N k.1 * ‖f (N + 1) k.2‖
      rw [norm_mul, norm_factors f N k.1]

theorem hasSum_factors (f : ℕ → ℕ → ℂ) (c : ℕ → ℂ)
    (hc : ∀ i, HasSum (f i) (c i)) (hn : ∀ i, Summable fun k => ‖f i k‖) (N : ℕ) :
    HasSum (factors f N) (∏ i ∈ Finset.range N, c (i + 1)) := by
  induction N with
  | zero => simpa [factors, Occupations] using (hasSum_fintype (fun _ : PUnit => (1 : ℂ)))
  | succ N ih =>
      rw [Finset.prod_range_succ]
      apply ih.mul (hc (N + 1))
      apply Summable.of_norm
      change Summable (fun k : Occupations (N + 1) => ‖factors f (N + 1) k‖)
      simpa only [norm_factors] using
        summable_factors_nonneg (fun i k => ‖f i k‖) (fun _ _ => norm_nonneg _) hn (N + 1)



def modePhase (q : ℕ → ℂ) (N : ℕ) (k : Occupations N) : ℂ :=
  factors (fun i n => (q i) ^ n) N k

def modePrefactor (b a : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∏ i ∈ Finset.range N, (normal (b (i + 1)) * normal (a (i + 1)))

def modeExponent (b a q : ℕ → ℂ) (N : ℕ) : ℂ :=
  ∑ i ∈ Finset.range N, star (b (i + 1)) * q (i + 1) * a (i + 1)

lemma mode_integrand (f g h : ℕ → ℕ → ℂ) :
    ∀ (N : ℕ) (k : Occupations N),
      star (factors f N k) * factors g N k * factors h N k =
        factors (fun i n => star (f i n) * g i n * h i n) N k
  | 0, _ => by simp [factors]
  | N + 1, k => by
      simp only [factors, star_mul, ← mode_integrand f g h N k.1]
      ring

theorem finite_coherent_overlap (b a q : ℕ → ℂ) (N : ℕ) :
    HasSum (fun k => star (coherentModes b N k) * modePhase q N k * coherentModes a N k)
      (modePrefactor b a N * Complex.exp (modeExponent b a q N)) := by
  simpa only [coherentModes, modePhase, mode_integrand, Finset.prod_mul_distrib,
    modePrefactor, modeExponent, ← Complex.exp_sum] using
    hasSum_factors (fun i k => star (coherent (b i) k) * (q i) ^ k * coherent (a i) k)
      (fun i => normal (b i) * normal (a i) * Complex.exp (star (b i) * q i * a i))
      (fun i => oneMode_overlap (b i) (a i) (q i))
      (fun i => overlap_norm_summable (b i) (a i) (q i)) N



theorem finite_sine_overlap (b a q : ℕ → ℂ) (N : ℕ) :
    HasSum (fun k => star (sineModes b N k) * modePhase q N k * sineModes a N k)
      (modePrefactor b a N * Complex.sinh (modeExponent b a q N)) := by
  let F := fun (u v : ℕ → ℂ) (k : Occupations N) =>
    star (coherentModes u N k) * modePhase q N k * coherentModes v N k
  have h := HasSum.mul_left (1 / 4 : ℂ)
    ((((finite_coherent_overlap b a q N).sub (finite_coherent_overlap b (-a) q N)).sub
      (finite_coherent_overlap (-b) a q N)).add (finite_coherent_overlap (-b) (-a) q N))
  have terms : (fun k => star (sineModes b N k) * modePhase q N k * sineModes a N k) =
      fun k => (1 / 4 : ℂ) * (F b a k - F b (-a) k - F (-b) a k + F (-b) (-a) k) := by
    funext k
    change (starRingEnd ℂ) (sineModes b N k) * modePhase q N k * sineModes a N k = _
    simp only [sineModes, F, map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_I]
    have hi : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp
    ring_nf
    simp [Complex.I_sq] <;> ring
  have hp : ∀ z : ℂ, normal (-z) = normal z := by
    intro z
    simp [normal, Complex.normSq_eq_norm_sq]
  have hr : modeExponent b (-a) q N = -modeExponent b a q N := by
    simp only [modeExponent, Pi.neg_apply, ← Finset.sum_neg_distrib, mul_neg]
  have hl : modeExponent (-b) a q N = -modeExponent b a q N := by
    simp only [modeExponent, Pi.neg_apply, star_neg, neg_mul, ← Finset.sum_neg_distrib]
  have hb : modeExponent (-b) (-a) q N = modeExponent b a q N := by
    simp only [modeExponent, Pi.neg_apply, star_neg, neg_mul, mul_neg, neg_neg]
  have value : (1 / 4 : ℂ) * (modePrefactor b a N * Complex.exp (modeExponent b a q N) -
      modePrefactor b (-a) N * Complex.exp (modeExponent b (-a) q N) -
      modePrefactor (-b) a N * Complex.exp (modeExponent (-b) a q N) +
      modePrefactor (-b) (-a) N * Complex.exp (modeExponent (-b) (-a) q N)) =
      modePrefactor b a N * Complex.sinh (modeExponent b a q N) := by
    rw [hr, hl, hb]
    simp only [modePrefactor, Pi.neg_apply, hp, Complex.sinh]
    ring
  rw [terms]
  exact value ▸ h





lemma energy_phase (c : ℂ) : ∀ (N : ℕ) (k : Occupations N),
    modePhase (fun i => Complex.exp (c * i)) N k =
      Complex.exp (c * (occupationEnergy N k : ℂ))
  | 0, _ => by simp [modePhase, factors, occupationEnergy]
  | N + 1, k => by
      change modePhase (fun i => Complex.exp (c * i)) N k.1 *
        Complex.exp (c * (N + 1 : ℕ)) ^ k.2 = _
      rw [energy_phase c N k.1, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast [occupationEnergy]
      ring

theorem boosted_overlap (b a : ℕ → ℂ) (η : ℝ) (m N : ℕ) :
    boostedOverlap b a η m N = modePrefactor b a N * Complex.sinh
      (modeExponent b a (fun i => Complex.exp (Complex.I * (η : ℂ) * m * i)) N) := by
  simpa only [boostedOverlap, energy_phase] using
    (finite_sine_overlap b a (fun i => Complex.exp (Complex.I * (η : ℂ) * m * i)) N).tsum_eq






end Solve538Fourier

end
end

section

open Complex BigOperators
noncomputable section
namespace Solve538Fourier

def modeIntensity (a : ℕ → ℂ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, Complex.normSq (a (i + 1))

def intensityPolynomial (a : ℕ → ℂ) (N : ℕ) (z : ℝ) : ℝ :=
  ∑ i ∈ Finset.range N, Complex.normSq (a (i + 1)) * z ^ (i + 1)



lemma star_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, mul_comm]
  exact Complex.mul_conj z

lemma prefactor_self (a : ℕ → ℂ) (N : ℕ) :
    modePrefactor a a N = (Real.exp (-(modeIntensity a N)) : ℂ) := by
  rw [modePrefactor, Complex.ofReal_exp, modeIntensity, ← Finset.sum_neg_distrib,
    Complex.ofReal_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [normal, Complex.ofReal_exp, ← Complex.exp_add]
  push_cast
  congr 1
  ring

lemma exponent_self (a : ℕ → ℂ) (N : ℕ) (z : ℝ) :
    modeExponent a a (fun i => (z : ℂ) ^ i) N = (intensityPolynomial a N z : ℂ) := by
  rw [modeExponent, intensityPolynomial, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.normSq_eq_norm_sq, ← star_self]
  ring

lemma power_phase (z : ℂ) : ∀ (N : ℕ) (k : Occupations N),
    modePhase (fun i => z ^ i) N k = z ^ occupationEnergy N k
  | 0, _ => by simp [modePhase, factors, occupationEnergy]
  | N + 1, k => by
      change modePhase (fun i => z ^ i) N k.1 * (z ^ (N + 1)) ^ k.2 = _
      rw [power_phase z N k.1, ← pow_mul, ← pow_add]
      rfl

theorem probability_generating (a : ℕ → ℂ) (N : ℕ) (z : ℝ) :
    HasSum (fun k => probability a N k * z ^ occupationEnergy N k)
      (Real.exp (-(modeIntensity a N)) * Real.sinh (intensityPolynomial a N z)) := by
  apply Complex.hasSum_ofReal.mp
  have h := finite_sine_overlap a a (fun i => (z : ℂ) ^ i) N
  rw [prefactor_self, exponent_self, ← Complex.ofReal_sinh, ← Complex.ofReal_mul] at h
  have term : ∀ k : Occupations N,
      star (sineModes a N k) * modePhase (fun i => (z : ℂ) ^ i) N k * sineModes a N k =
      ((probability a N k * z ^ occupationEnergy N k : ℝ) : ℂ) := by
    intro k
    rw [power_phase, Complex.ofReal_mul, Complex.ofReal_pow, probability, ← star_self]
    ring
  simpa only [term] using h

def totalOddMass (a : ℕ → ℂ) (N : ℕ) : ℝ :=
  Real.exp (-(modeIntensity a N)) * Real.sinh (modeIntensity a N)

theorem probability_total (a : ℕ → ℂ) (N : ℕ) :
    HasSum (probability a N) (totalOddMass a N) := by
  simpa [intensityPolynomial, modeIntensity, totalOddMass] using probability_generating a N 1











lemma phase_distance (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ = 2 * |Real.sin (t / 2)| := by
  have hl : 0 ≤ ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ := norm_nonneg _
  have hr : (0 : ℝ) ≤ 2 * |Real.sin (t / 2)| := by positivity
  apply le_antisymm
  all_goals apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  all_goals
    have he : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ^ 2 =
        (2 * |Real.sin (t / 2)|) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, mul_comm Complex.I, Complex.exp_ofReal_mul_I,
        Complex.normSq_apply, mul_pow, sq_abs]
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, mul_zero,
        zero_mul, mul_one, add_zero, zero_add, sub_zero]
      have hc := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at hc
      nlinarith [Real.sin_sq_add_cos_sq t, Real.sin_sq_add_cos_sq (t / 2)]
    linarith

theorem clockWeight_formula (η : ℝ) (e : ℕ) :
    clockWeight η e = if 16 < e then 2 * |Real.sin (η * e / 2)| else 0 := by
  unfold clockWeight
  rw [phase_distance (η * e)]

lemma clockWeight_nonneg (η : ℝ) (e : ℕ) : 0 ≤ clockWeight η e := by
  unfold clockWeight
  split <;> positivity

lemma clockWeight_le_two (η : ℝ) (e : ℕ) : clockWeight η e ≤ 2 := by
  unfold clockWeight
  split
  · calc
      _ ≤ ‖Complex.exp (Complex.I * (η * e : ℝ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, norm_one, one_add_one_eq_two]
  · norm_num







end Solve538Fourier

end
end

section

open Complex BigOperators
noncomputable section
namespace Solve538Fourier

def particleCount : (N : ℕ) → Occupations N → ℕ
  | 0, _ => 0
  | N + 1, k => particleCount N k.1 + k.2

def occupationMass (w : ℕ → ℝ) (N : ℕ) (k : Occupations N) : ℝ :=
  factors (fun i j => (w i) ^ j / (j.factorial : ℝ)) N k

lemma coherent_neg (z : ℂ) (n : ℕ) :
    coherent (-z) n = (-1 : ℂ) ^ n * coherent z n := by
  have h : normal (-z) = normal z := by simp [normal, Complex.normSq_eq_norm_sq]
  rw [coherent, coherent, h, neg_pow]
  ring

lemma coherentModes_neg (a : ℕ → ℂ) : ∀ (N : ℕ) (k : Occupations N),
    coherentModes (-a) N k = (-1 : ℂ) ^ particleCount N k * coherentModes a N k
  | 0, _ => by simp [coherentModes, factors, particleCount]
  | N + 1, k => by
      change coherentModes (-a) N k.1 * coherent (-(a (N + 1))) k.2 =
        (-1 : ℂ) ^ (particleCount N k.1 + k.2) *
          (coherentModes a N k.1 * coherent (a (N + 1)) k.2)
      rw [coherentModes_neg a N k.1, coherent_neg, pow_add]
      ring

lemma coherent_norm_sq (z : ℂ) (n : ℕ) :
    ‖coherent z n‖ ^ 2 = Real.exp (-Complex.normSq z) * (Complex.normSq z) ^ n / n.factorial := by
  have hnormal : ‖normal z‖ ^ 2 = Real.exp (-Complex.normSq z) := by
    rw [normal, Complex.norm_real]
    change |Real.exp (-Complex.normSq z / 2)| ^ 2 = _
    rw [abs_of_pos (Real.exp_pos _), pow_two, ← Real.exp_add]
    congr 1
    ring
  have hs : ‖(Real.sqrt (n.factorial : ℝ) : ℂ)‖ ^ 2 = (n.factorial : ℝ) := by
    rw [Complex.norm_real]
    change |Real.sqrt (n.factorial : ℝ)| ^ 2 = _
    rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  have hz : (‖z‖ ^ n) ^ 2 = (Complex.normSq z) ^ n := by
    rw [Complex.normSq_eq_norm_sq, ← pow_mul, ← pow_mul, Nat.mul_comm n 2]
  rw [coherent, norm_div, norm_mul, norm_pow, div_pow, mul_pow, hnormal, hs, hz]

lemma coherentModes_norm_sq (a : ℕ → ℂ) : ∀ (N : ℕ) (k : Occupations N),
    ‖coherentModes a N k‖ ^ 2 =
      Real.exp (-(modeIntensity a N)) * occupationMass (Complex.normSq ∘ a) N k
  | 0, _ => by simp [coherentModes, factors, modeIntensity, occupationMass]
  | N + 1, k => by
      change ‖coherentModes a N k.1 * coherent (a (N + 1)) k.2‖ ^ 2 =
        Real.exp (-(modeIntensity a (N + 1))) *
          (occupationMass (Complex.normSq ∘ a) N k.1 *
            ((Complex.normSq (a (N + 1))) ^ k.2 / k.2.factorial))
      rw [norm_mul, mul_pow, coherentModes_norm_sq a N k.1, coherent_norm_sq]
      have h : modeIntensity a (N + 1) = modeIntensity a N + Complex.normSq (a (N + 1)) := by
        exact Finset.sum_range_succ _ _
      rw [h, neg_add, Real.exp_add]
      ring

theorem probability_occupation_mass (a : ℕ → ℂ) (N : ℕ) (k : Occupations N) :
    probability a N k =
      if Odd (particleCount N k) then
        Real.exp (-(modeIntensity a N)) * occupationMass (Complex.normSq ∘ a) N k
      else 0 := by
  obtain h | h := Nat.even_or_odd (particleCount N k)
  · have h' : ¬ Odd (particleCount N k) := Nat.not_odd_iff_even.mpr h
    simp [probability, sineModes, coherentModes_neg, h.neg_pow, h']
  · rw [if_pos h, ← coherentModes_norm_sq]
    unfold probability sineModes
    rw [coherentModes_neg, h.neg_pow, one_pow]
    have eq : (coherentModes a N k - -1 * coherentModes a N k) / (2 * Complex.I) =
        coherentModes a N k / Complex.I := by ring
    rw [eq, norm_div, Complex.norm_I, div_one]



def appendOccupation (N j : ℕ) : Occupations N ↪ Occupations (N + 1) :=
  ⟨fun k => (k, j), fun _ _ eq => congrArg Prod.fst eq⟩







































lemma sin_vertical_norm_le (x y : ℝ) :
    ‖Complex.sin ((x : ℂ) - (y : ℂ) * Complex.I)‖ ≤ Real.cosh y := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.cosh_pos y).le).mp
  rw [← Complex.normSq_eq_norm_sq, Complex.sin_sub, Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, sub_zero, mul_one, add_zero, zero_add, zero_sub]
  have h : Real.sin x ^ 2 * Real.cosh y ^ 2 + Real.cos x ^ 2 * Real.sinh y ^ 2 =
      Real.sinh y ^ 2 + Real.sin x ^ 2 := by
    calc
      _ = Real.sin x ^ 2 * (Real.cosh y ^ 2 - Real.sinh y ^ 2) +
          (Real.sin x ^ 2 + Real.cos x ^ 2) * Real.sinh y ^ 2 := by ring
      _ = _ := by rw [Real.cosh_sq_sub_sinh_sq, Real.sin_sq_add_cos_sq]; ring
  have hsin : Real.sin x ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
  calc
    _ = Real.sin x ^ 2 * Real.cosh y ^ 2 + Real.cos x ^ 2 * Real.sinh y ^ 2 := by ring
    _ ≤ Real.cosh y ^ 2 := by rw [h]; linarith [Real.cosh_sq_sub_sinh_sq y]

lemma firstShape_abs_le (n : ℕ) (hn : 0 < n) :
    |firstShape n| ≤ (32 / (n : ℝ)) ^ 8 := by
  have hr : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [firstShape, abs_pow, abs_div, abs_of_pos (by positivity : 0 < ((n : ℝ) / 32))]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ ≤ 1 / ((n : ℝ) / 32) := div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    _ = _ := by field_simp

lemma secondShape_norm_le (n : ℕ) (hn : 0 < n) :
    ‖secondShape n‖ ≤ (32 * Real.cosh (1 / 32)) ^ 8 / (2 * (n : ℝ) ^ 7) := by
  let w : ℂ := (n : ℂ) - Complex.I
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnorm : (n : ℝ) ≤ ‖w‖ := by
    have h := Complex.abs_re_le_norm w
    simpa [w, Complex.sub_re, abs_of_nonneg hnR.le] using h
  have hpos : 0 < ‖w‖ := hnR.trans_le hnorm
  have hi : 1 + Complex.I * (n : ℂ) = Complex.I * w := by
    change 1 + Complex.I * (n : ℂ) = Complex.I * ((n : ℂ) - Complex.I)
    rw [mul_sub, ← pow_two, Complex.I_sq]
    ring
  have harg : w / 32 =
      (((n : ℝ) / 32 : ℝ) : ℂ) - ((1 / 32 : ℝ) : ℂ) * Complex.I := by
    simp [w] <;> ring
  have hsin : ‖Complex.sin (w / 32)‖ ≤ Real.cosh (1 / 32) := by
    rw [harg]
    exact sin_vertical_norm_le _ _
  unfold secondShape
  change ‖((1 + Complex.I * (n : ℂ)) / 2) *
    Complex.exp ((-(rapidity * n) : ℝ) * Complex.I) * (Complex.sin (w / 32) / (w / 32)) ^ 8‖ ≤ _
  rw [hi]
  simp only [norm_mul, norm_div, norm_pow, Complex.norm_I, one_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_ofNat]
  calc
    _ ≤ ‖w‖ / 2 * (Real.cosh (1 / 32) / (‖w‖ / 32)) ^ 8 := by gcongr
    _ = (32 * Real.cosh (1 / 32)) ^ 8 / (2 * ‖w‖ ^ 7) := by
      field_simp [hpos.ne'] <;> ring
    _ ≤ _ := by gcongr

theorem first_intensity_bound (n : ℕ) (hn : 0 < n) :
    Complex.normSq (firstDisplacement n) ≤ firstStrength ^ 2 * 32 ^ 16 / (n : ℝ) ^ 15 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnrm : ‖firstDisplacement n‖ ^ 2 =
      firstStrength ^ 2 * n * (firstShape n) ^ 2 := by
    unfold firstDisplacement
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_pow, mul_pow, Real.sq_sqrt hnR.le]
  rw [Complex.normSq_eq_norm_sq, hnrm]
  calc
    _ ≤ firstStrength ^ 2 * n * ((32 / (n : ℝ)) ^ 8) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [← sq_abs (firstShape n)]
      exact pow_le_pow_left₀ (abs_nonneg _) (firstShape_abs_le n hn) 2
    _ = _ := by field_simp [hnR.ne'] <;> ring

theorem second_intensity_bound (n : ℕ) (hn : 0 < n) :
    Complex.normSq (secondDisplacement n) ≤
      secondStrength ^ 2 * (32 * Real.cosh (1 / 32)) ^ 16 / (4 * (n : ℝ) ^ 13) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnrm : ‖secondDisplacement n‖ ^ 2 =
      secondStrength ^ 2 * n * ‖secondShape n‖ ^ 2 := by
    unfold secondDisplacement
    change ‖Complex.I * (secondStrength * Real.sqrt n : ℝ) *
      (starRingEnd ℂ) (secondShape n)‖ ^ 2 = _
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_conj,
      Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, Real.sq_sqrt hnR.le]
  rw [Complex.normSq_eq_norm_sq, hnrm]
  calc
    _ ≤ secondStrength ^ 2 * n * ((32 * Real.cosh (1 / 32)) ^ 8 / (2 * (n : ℝ)^7))^2 := by
      gcongr
      exact secondShape_norm_le n hn
    _ = _ := by field_simp [hnR.ne'] <;> ring

/-- Comparison with the telescoping reciprocal-square tail. The bound is
uniform in the endpoint of the retained Fourier extension. -/
theorem finite_intensity_tail (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (p N K : ℕ)
    (hN : 0 < N) (hw : ∀ n : ℕ, 0 < n → w n ≤ C / (n : ℝ) ^ (p + 2)) :
    (∑ i ∈ Finset.range K, w (N + i + 1)) ≤ C / (N : ℝ) ^ (p + 1) := by
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hstep (i : ℕ) :
      w (N + i + 1) ≤ (C / (N : ℝ)^p) *
        (1 / ((N + i : ℕ) : ℝ) - 1 / ((N + (i + 1) : ℕ) : ℝ)) := by
    let x : ℝ := (N + i : ℕ)
    have hx : 0 < x := by
      dsimp [x]
      exact_mod_cast (show 0 < N + i by omega)
    have hNx : (N : ℝ) ≤ x + 1 := by dsimp [x]; push_cast; linarith [show (0 : ℝ) ≤ (i : ℝ) by positivity]
    have hn : ((N + i + 1 : ℕ) : ℝ) = x + 1 := by dsimp [x]; push_cast; ring
    have hm : ((N + (i + 1) : ℕ) : ℝ) = x + 1 := by
      rw [← Nat.add_assoc, hn]
    rw [hm]
    change w (N + i + 1) ≤ (C / (N : ℝ)^p) * (1 / x - 1 / (x + 1))
    calc
      _ ≤ C / (x + 1) ^ (p + 2) := by rw [← hn]; exact hw _ (by omega)
      _ ≤ C / ((N : ℝ)^p * (x + 1)^2) := by
        rw [pow_add]
        apply div_le_div_of_nonneg_left hC (by positivity)
        gcongr
      _ = (C / (N : ℝ)^p) * (1 / (x + 1)^2) := by
        rw [div_eq_mul_inv, mul_inv]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hxp : 0 < x + 1 := by linarith
        field_simp [hx, hxp]
        nlinarith
  calc
    _ ≤ ∑ i ∈ Finset.range K, (C / (N : ℝ)^p) *
        (1 / ((N + i : ℕ) : ℝ) - 1 / ((N + (i + 1) : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun i _ => hstep i
    _ = (C / (N : ℝ)^p) * (1 / (N : ℝ) - 1 / ((N + K : ℕ) : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
      simp
    _ ≤ (C / (N : ℝ)^p) * (1 / (N : ℝ)) := by
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
    _ = _ := by rw [pow_succ]; ring

theorem first_fourier_tail (N K : ℕ) (hN : 0 < N) :
    (∑ i ∈ Finset.range K, Complex.normSq (firstDisplacement (N + i + 1))) ≤
      firstStrength ^ 2 * 32 ^ 16 / (N : ℝ) ^ 14 := by
  exact finite_intensity_tail (Complex.normSq ∘ firstDisplacement) _ (by positivity)
    13 N K hN first_intensity_bound

theorem second_fourier_tail (N K : ℕ) (hN : 0 < N) :
    (∑ i ∈ Finset.range K, Complex.normSq (secondDisplacement (N + i + 1))) ≤
      (secondStrength ^ 2 * (32 * Real.cosh (1 / 32)) ^ 16 / 4) / (N : ℝ) ^ 12 := by
  apply finite_intensity_tail (Complex.normSq ∘ secondDisplacement) _ (by positivity) 11 N K hN
  intro n hn
  exact (second_intensity_bound n hn).trans_eq (by ring)

end Solve538Fourier

end
end

section

open BigOperators
namespace Solve538Fourier

/-- Rational endpoints are rounded outwards to a fixed integer grid after
each operation. The integer computations provide replayable certificates. -/
structure Interval where
  lo : ℚ
  hi : ℚ
  deriving Repr

namespace Interval

def grid : ℚ := 10 ^ 18

lemma grid_pos : 0 < grid := by norm_num [grid]

def roundDown (x : ℚ) : ℚ := (⌊x * grid⌋ : ℚ) / grid
def roundUp (x : ℚ) : ℚ := (⌈x * grid⌉ : ℚ) / grid

lemma roundDown_le (x : ℚ) : roundDown x ≤ x :=
  (div_le_iff₀ grid_pos).mpr (Int.floor_le _)

lemma le_roundUp (x : ℚ) : x ≤ roundUp x :=
  (le_div_iff₀ grid_pos).mpr (Int.le_ceil _)

def out (l u : ℚ) : Interval := ⟨roundDown l, roundUp u⟩
def point (r : ℚ) : Interval := out r r

def Contains (I : Interval) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

lemma out_contains {l u : ℚ} {x : ℝ} (hl : (l : ℝ) ≤ x) (hu : x ≤ (u : ℝ)) :
    (out l u).Contains x :=
  ⟨(by exact_mod_cast roundDown_le l : ((roundDown l : ℚ) : ℝ) ≤ (l : ℝ)).trans hl,
    hu.trans (by exact_mod_cast le_roundUp u)⟩

lemma point_contains (r : ℚ) : (point r).Contains (r : ℝ) := out_contains le_rfl le_rfl

def add (I J : Interval) : Interval := out (I.lo + J.lo) (I.hi + J.hi)
def neg (I : Interval) : Interval := out (-I.hi) (-I.lo)
def sub (I J : Interval) : Interval := add I (neg J)

lemma add_contains {I J : Interval} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (add I J).Contains (x + y) := by
  apply out_contains
  · exact_mod_cast add_le_add hx.1 hy.1
  · exact_mod_cast add_le_add hx.2 hy.2

lemma neg_contains {I : Interval} {x : ℝ} (hx : I.Contains x) : (neg I).Contains (-x) := by
  apply out_contains
  · exact_mod_cast neg_le_neg hx.2
  · exact_mod_cast neg_le_neg hx.1

lemma sub_contains {I J : Interval} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (sub I J).Contains (x - y) := by
  rw [sub_eq_add_neg]
  exact add_contains hx (neg_contains hy)

def mul (I J : Interval) : Interval :=
  out (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)))
      (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)))

private lemma scale_bounds (a l u x : ℝ) (hl : l ≤ x) (hu : x ≤ u) :
    min (a*l) (a*u) ≤ a*x ∧ a*x ≤ max (a*l) (a*u) := by
  by_cases h : 0 ≤ a
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl h),
      (mul_le_mul_of_nonneg_left hu h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu (le_of_not_ge h)),
      (mul_le_mul_of_nonpos_left hl (le_of_not_ge h)).trans (le_max_left _ _)⟩

lemma mul_contains {I J : Interval} {x y : ℝ} (hx : I.Contains x) (hy : J.Contains y) :
    (mul I J).Contains (x * y) := by
  have h₁ := scale_bounds (I.lo : ℝ) J.lo J.hi y hy.1 hy.2
  have h₂ := scale_bounds (I.hi : ℝ) J.lo J.hi y hy.1 hy.2
  have h₃ : min ((I.lo : ℝ)*y) ((I.hi : ℝ)*y) ≤ x*y ∧
      x*y ≤ max ((I.lo : ℝ)*y) ((I.hi : ℝ)*y) := by
    simpa only [mul_comm] using scale_bounds y I.lo I.hi x hx.1 hx.2
  apply out_contains
  · push_cast
    exact (min_le_min h₁.1 h₂.1).trans h₃.1
  · push_cast
    exact h₃.2.trans (max_le_max h₁.2 h₂.2)





def abs (I : Interval) : Interval := out (max 0 (max I.lo (-I.hi))) (max |I.lo| |I.hi|)

lemma abs_contains {I : Interval} {x : ℝ} (hx : I.Contains x) : I.abs.Contains |x| := by
  apply out_contains
  · push_cast
    exact max_le (abs_nonneg x) (max_le (hx.1.trans (le_abs_self x))
      ((neg_le_neg hx.2).trans (neg_le_abs x)))
  · push_cast
    apply abs_le.mpr
    constructor
    · have hl : -(I.lo : ℝ) ≤ max |(I.lo : ℝ)| |(I.hi : ℝ)| :=
        (neg_le_abs _).trans (le_max_left _ _)
      exact (by simpa only [neg_neg] using neg_le_neg hl : -_ ≤ (I.lo : ℝ)).trans hx.1
    · exact hx.2.trans ((le_abs_self _).trans (le_max_right _ _))

def widen (I : Interval) (ε : ℚ) : Interval := out (I.lo - ε) (I.hi + ε)

lemma widen_contains {I : Interval} {x y : ℝ} {ε : ℚ}
    (hx : I.Contains x) (hy : |y-x| ≤ (ε : ℝ)) : (widen I ε).Contains y := by
  obtain ⟨hl, hu⟩ := abs_le.mp hy
  apply out_contains
  · push_cast
    linarith [hx.1]
  · push_cast
    linarith [hx.2]

def pow (I : Interval) : ℕ → Interval
  | 0 => point 1
  | n + 1 => mul (I.pow n) I

lemma pow_contains {I : Interval} {x : ℝ} (hx : I.Contains x) :
    ∀ n, (I.pow n).Contains (x ^ n)
  | 0 => by simpa only [pow, pow_zero, Rat.cast_one] using point_contains 1
  | n + 1 => by simpa only [pow, pow_succ] using mul_contains (pow_contains hx n) hx

def sum (f : ℕ → Interval) : ℕ → Interval
  | 0 => point 0
  | n + 1 => add (sum f n) (f n)

lemma sum_contains (f : ℕ → Interval) (x : ℕ → ℝ) (h : ∀ i, (f i).Contains (x i)) :
    ∀ n, (sum f n).Contains (∑ i ∈ Finset.range n, x i)
  | 0 => by simpa only [sum, Finset.range_zero, Finset.sum_empty, Rat.cast_zero] using point_contains 0
  | n + 1 => by simpa only [sum, Finset.sum_range_succ] using add_contains (sum_contains f x h n) (h n)

def expSmall (I : Interval) (n : ℕ) : Interval :=
  widen (sum (fun j => mul (I.pow j) (point (1 / (j.factorial : ℚ)))) n)
    ((n + 1 : ℕ) / ((n.factorial : ℚ) * n))

lemma expSmall_contains {I : Interval} {x : ℝ} (hx : I.Contains x) (hunit : |x| ≤ 1)
    {n : ℕ} (hn : 0 < n) : (expSmall I n).Contains (Real.exp x) := by
  apply widen_contains
  · apply sum_contains _ (fun j => x ^ j / j.factorial)
    intro j
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_inv, div_eq_mul_inv, one_mul] using
      mul_contains (pow_contains hx j) (point_contains (1 / (j.factorial : ℚ)))
  · have hpow : |x| ^ n ≤ 1 := by
      calc
        _ ≤ 1 ^ n := pow_le_pow_left₀ (abs_nonneg _) hunit n
        _ = _ := one_pow _
    have hp := mul_le_mul_of_nonneg_right hpow
      (show 0 ≤ ((n + 1 : ℕ) : ℝ) / ((n.factorial : ℝ) * n) by positivity)
    push_cast
    exact (Real.exp_bound hunit hn).trans (by simpa only [one_mul, Nat.cast_succ, Nat.cast_add, Nat.cast_one] using hp)





end Interval

namespace Interval

lemma lower_le_of_contains {I : Interval} {x : ℝ} {q : ℚ}
    (hx : I.Contains x) (hq : q ≤ I.lo) : (q : ℝ) ≤ x :=
  (by exact_mod_cast hq : (q : ℝ) ≤ I.lo).trans hx.1

lemma le_upper_of_contains {I : Interval} {x : ℝ} {q : ℚ}
    (hx : I.Contains x) (hq : I.hi ≤ q) : x ≤ (q : ℝ) :=
  hx.2.trans (by exact_mod_cast hq)

def absUpper (I : Interval) : ℚ := max |I.lo| |I.hi|

lemma abs_le_absUpper {I : Interval} {x : ℝ} (hx : I.Contains x) :
    |x| ≤ (I.absUpper : ℝ) := by
  have hl : -x ≤ -(I.lo : ℝ) := neg_le_neg hx.1
  rw [abs_le]
  unfold absUpper
  push_cast
  constructor
  · exact neg_le.mp (hl.trans ((neg_le_abs _).trans (le_max_left _ _)))
  · exact hx.2.trans ((le_abs_self _).trans (le_max_right _ _))

def logTwo : Interval := ⟨69314718055994 / 10^14, 69314718055995 / 10^14⟩

theorem logTwo_contains : logTwo.Contains (Real.log 2) := by
  have hL := expSmall_contains (point_contains logTwo.lo) (n := 20)
    (by norm_num [logTwo]) (by decide)
  have hU := expSmall_contains (point_contains logTwo.hi) (n := 20)
    (by norm_num [logTwo]) (by decide)
  have h1 := le_upper_of_contains (q := 2) hL (by decide +kernel)
  have h2 := lower_le_of_contains (q := 2) hU (by decide +kernel)
  rw [Rat.cast_ofNat, ← Real.exp_log (show (0 : ℝ) < 2 by norm_num), Real.exp_le_exp] at h1 h2
  exact ⟨h1, h2⟩

end Interval

structure ComplexInterval where
  re : Interval
  im : Interval
  deriving Repr

namespace ComplexInterval

def Contains (I : ComplexInterval) (z : ℂ) : Prop := I.re.Contains z.re ∧ I.im.Contains z.im

def point (r i : ℚ) : ComplexInterval := ⟨Interval.point r, Interval.point i⟩

lemma point_contains (r i : ℚ) : (point r i).Contains ⟨(r : ℝ), (i : ℝ)⟩ :=
  ⟨Interval.point_contains r, Interval.point_contains i⟩

def ofReal (I : Interval) : ComplexInterval := ⟨I, Interval.point 0⟩

lemma ofReal_contains {I : Interval} {x : ℝ} (hx : I.Contains x) :
    (ofReal I).Contains (x : ℂ) :=
  ⟨hx, by simpa only [ofReal, Rat.cast_zero, Complex.ofReal_im] using Interval.point_contains 0⟩

def add (I J : ComplexInterval) : ComplexInterval := ⟨I.re.add J.re, I.im.add J.im⟩
def neg (I : ComplexInterval) : ComplexInterval := ⟨I.re.neg, I.im.neg⟩
def sub (I J : ComplexInterval) : ComplexInterval := ⟨I.re.sub J.re, I.im.sub J.im⟩

def mul (I J : ComplexInterval) : ComplexInterval :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im), (I.re.mul J.im).add (I.im.mul J.re)⟩

lemma add_contains {I J : ComplexInterval} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.add J).Contains (z+w) :=
  ⟨Interval.add_contains hz.1 hw.1, Interval.add_contains hz.2 hw.2⟩

lemma neg_contains {I : ComplexInterval} {z : ℂ} (hz : I.Contains z) :
    I.neg.Contains (-z) := ⟨Interval.neg_contains hz.1, Interval.neg_contains hz.2⟩

lemma sub_contains {I J : ComplexInterval} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.sub J).Contains (z-w) :=
  ⟨Interval.sub_contains hz.1 hw.1, Interval.sub_contains hz.2 hw.2⟩



lemma mul_contains {I J : ComplexInterval} {z w : ℂ} (hz : I.Contains z) (hw : J.Contains w) :
    (I.mul J).Contains (z*w) :=
  ⟨Interval.sub_contains (Interval.mul_contains hz.1 hw.1) (Interval.mul_contains hz.2 hw.2),
   Interval.add_contains (Interval.mul_contains hz.1 hw.2) (Interval.mul_contains hz.2 hw.1)⟩

def scale (I : ComplexInterval) (q : ℚ) : ComplexInterval :=
  ⟨I.re.mul (Interval.point q), I.im.mul (Interval.point q)⟩

lemma scale_contains {I : ComplexInterval} {z : ℂ} (hz : I.Contains z) (q : ℚ) :
    (I.scale q).Contains (z * (q : ℂ)) := by
  have hx := Interval.mul_contains hz.1 (Interval.point_contains q)
  have hy := Interval.mul_contains hz.2 (Interval.point_contains q)
  simpa only [Contains, scale, ← Complex.ofReal_ratCast, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, zero_add] using And.intro hx hy

def normSq (I : ComplexInterval) : Interval := (I.re.mul I.re).add (I.im.mul I.im)

lemma normSq_contains {I : ComplexInterval} {z : ℂ} (hz : I.Contains z) :
    I.normSq.Contains (Complex.normSq z) := by
  rw [Complex.normSq_apply]
  exact Interval.add_contains (Interval.mul_contains hz.1 hz.1) (Interval.mul_contains hz.2 hz.2)

def widen (I : ComplexInterval) (ε : ℚ) : ComplexInterval :=
  ⟨I.re.widen ε, I.im.widen ε⟩

lemma widen_contains {I : ComplexInterval} {z w : ℂ} {ε : ℚ}
    (hz : I.Contains z) (hw : ‖w-z‖ ≤ (ε : ℝ)) : (I.widen ε).Contains w :=
  ⟨Interval.widen_contains hz.1 ((Complex.abs_re_le_norm _).trans hw),
    Interval.widen_contains hz.2 ((Complex.abs_im_le_norm _).trans hw)⟩

def pow (I : ComplexInterval) : ℕ → ComplexInterval
  | 0 => point 1 0
  | n + 1 => mul (pow I n) I

lemma pow_contains {I : ComplexInterval} {z : ℂ} (hz : I.Contains z) :
    ∀ n, (I.pow n).Contains (z ^ n)
  | 0 => by
    rw [pow, pow_zero]
    convert point_contains 1 0 using 1
    apply Complex.ext <;> norm_num
  | n + 1 => by simpa only [pow, pow_succ] using mul_contains (pow_contains hz n) hz

def squares (I : ComplexInterval) : ℕ → ComplexInterval
  | 0 => I
  | k + 1 => let J := squares I k; J.mul J

lemma squares_contains {I : ComplexInterval} {z : ℂ} (hz : I.Contains z) :
    ∀ k : ℕ, (I.squares k).Contains (z ^ (2 ^ k : ℕ))
  | 0 => by simpa only [squares, pow_zero, pow_one] using hz
  | k + 1 => by simpa only [squares, pow_succ (2 : ℕ), pow_mul, pow_two] using
    mul_contains (squares_contains hz k) (squares_contains hz k)

def sum (f : ℕ → ComplexInterval) : ℕ → ComplexInterval
  | 0 => point 0 0
  | n + 1 => add (sum f n) (f n)

lemma sum_contains (f : ℕ → ComplexInterval) (z : ℕ → ℂ) (h : ∀ i, (f i).Contains (z i)) :
    ∀ n, (sum f n).Contains (∑ i ∈ Finset.range n, z i)
  | 0 => by
    rw [sum, Finset.range_zero, Finset.sum_empty]
    convert point_contains 0 0 using 1
    apply Complex.ext <;> norm_num
  | n + 1 => by simpa only [sum, Finset.sum_range_succ] using add_contains (sum_contains f z h n) (h n)

def expSmall (I : ComplexInterval) (terms : ℕ) : ComplexInterval :=
  (sum (fun j => (I.pow j).scale (1 / (j.factorial : ℚ))) terms).widen
    ((terms + 1 : ℕ) / ((terms.factorial : ℚ) * terms))

lemma expSmall_contains {I : ComplexInterval} {z : ℂ}
    (hz : I.Contains z) (hu : ‖z‖ ≤ 1) {n : ℕ} (hn : 0 < n) :
    (I.expSmall n).Contains (Complex.exp z) := by
  apply widen_contains
  · apply sum_contains _ (fun j => z ^ j / j.factorial)
    intro j
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_inv, ← Complex.ofReal_ratCast, Complex.ofReal_inv,
      Complex.ofReal_natCast, div_eq_mul_inv, one_mul] using
      scale_contains (pow_contains hz j) (1 / (j.factorial : ℚ))
  · have hpow : ‖z‖ ^ n ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg z) hu n
    have hp := mul_le_mul_of_nonneg_right hpow
      (show 0 ≤ ((n + 1 : ℕ) : ℝ) / ((n.factorial : ℝ) * n) by positivity)
    push_cast
    exact (Complex.exp_bound hu hn).trans
      (by simpa only [one_mul, Nat.cast_succ, Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using hp)

def expVia (I : ComplexInterval) (s terms : ℕ) : ComplexInterval :=
  ((I.scale (1 / (2 ^ s : ℕ))).expSmall terms).squares s

lemma expVia_contains {I : ComplexInterval} {z : ℂ} (hz : I.Contains z)
    (s : ℕ) {terms : ℕ} (ht : 0 < terms) (hu : ‖z‖ ≤ (2 ^ s : ℕ)) :
    (I.expVia s terms).Contains (Complex.exp z) := by
  have hScale : (0 : ℝ) < (2 ^ s : ℕ) := by positivity
  have hScaleC : ((2 ^ s : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  have hs : (I.scale (1 / (2 ^ s : ℕ))).Contains (z / (2 ^ s : ℕ)) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_inv, ← Complex.ofReal_ratCast, Complex.ofReal_inv,
      Complex.ofReal_natCast, div_eq_mul_inv, one_mul] using
      scale_contains hz (1 / (2 ^ s : ℕ))
  have hn : ‖z / (2 ^ s : ℕ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast, div_le_one hScale]
    exact hu
  have h := squares_contains (expSmall_contains hs hn ht) s
  rw [← Complex.exp_nat_mul, mul_comm ((2 ^ s : ℕ) : ℂ), div_mul_cancel₀ _ hScaleC] at h
  exact h

def unitPhase (I : Interval) (s terms : ℕ) : ComplexInterval :=
  (⟨Interval.point 0, I⟩ : ComplexInterval).expVia s terms

lemma unitPhase_contains {I : Interval} {x : ℝ} (hx : I.Contains x) (s : ℕ)
    {terms : ℕ} (ht : 0 < terms) (hu : |x| ≤ (2 ^ s : ℕ)) :
    (unitPhase I s terms).Contains (Complex.exp ((x : ℂ) * Complex.I)) := by
  unfold unitPhase
  refine expVia_contains ?_ s ht ?_
  · refine ⟨?_, ?_⟩
    · simpa only [Complex.mul_I_re, Complex.ofReal_im, neg_zero, Rat.cast_zero] using
        Interval.point_contains 0
    · simpa only [Complex.mul_I_im, Complex.ofReal_re] using hx
  · simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] using hu

end ComplexInterval
end Solve538Fourier

end

section

open BigOperators
namespace Solve538Fourier
namespace Arithmetic

private noncomputable def verticalArgument (n : ℕ) : ℂ := ((n : ℂ) - Complex.I) / 32

/-- The second profile with its prescribed translation factored out. -/
noncomputable def untranslatedSecondShape (n : ℕ) : ℂ :=
  ((1 + Complex.I * n) / 2) *
    (Complex.sin (verticalArgument n) / verticalArgument n) ^ 8

theorem secondShape_factor (n : ℕ) :
    secondShape n = untranslatedSecondShape n * Complex.exp ((-(rapidity * n) : ℝ) * Complex.I) := by
  unfold secondShape untranslatedSecondShape verticalArgument
  ring

noncomputable def firstIntensity (n : ℕ) : ℝ := firstStrength ^ 2 * n * (firstShape n) ^ 2
noncomputable def secondIntensity (n : ℕ) : ℝ := secondStrength ^ 2 * n * Complex.normSq (untranslatedSecondShape n)

theorem intensity_first_exact (n : ℕ) :
    Complex.normSq (firstDisplacement n) = firstIntensity n := by
  rw [firstDisplacement, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0:ℝ) ≤ n)]
  rfl

theorem intensity_second_exact (n : ℕ) :
    Complex.normSq (secondDisplacement n) = secondIntensity n := by
  unfold secondDisplacement secondIntensity
  change Complex.normSq (Complex.I * (↑(secondStrength * Real.sqrt n) : ℂ) *
    (starRingEnd ℂ) (secondShape n)) = _
  simp only [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_conj, mul_pow, sq_abs, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ n)]
  rw [secondShape_factor, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

noncomputable def mixedCore (n : ℕ) : ℂ :=
  (↑(firstStrength * secondStrength * n * firstShape n) : ℂ) * untranslatedSecondShape n

theorem mixed_term_exact (m n : ℕ) :
    star (secondDisplacement n) *
      Complex.exp (Complex.I * (rapidity : ℂ) * m * n) * firstDisplacement n =
    mixedCore n * Complex.exp (((((m : ℝ) - 1) * rapidity * n : ℝ) : ℂ) * Complex.I) := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have hsc : (↑(Real.sqrt n) : ℂ)^2 = (n : ℂ) := by
    simpa only [Complex.ofReal_pow, Complex.ofReal_natCast] using congrArg Complex.ofReal hs
  have hphase : Complex.exp ((-(rapidity * n) : ℝ) * Complex.I) *
      Complex.exp (Complex.I * (rapidity : ℂ) * m * n) =
      Complex.exp (((((m : ℝ) - 1) * rapidity * n : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [firstDisplacement, secondDisplacement, star_mul, star_mul, star_star, secondShape_factor]
  rw [show star Complex.I = -Complex.I by exact Complex.conj_I,
    show star (↑(secondStrength * Real.sqrt n) : ℂ) = ↑(secondStrength * Real.sqrt n) by
      exact Complex.conj_ofReal _, ← hphase]
  have hc : (↑(secondStrength * Real.sqrt n) : ℂ) * ↑(firstStrength * Real.sqrt n * firstShape n) =
      (↑(firstStrength * secondStrength * n * firstShape n) : ℂ) := by
    push_cast
    calc
      _ = ↑firstStrength * ↑secondStrength * (↑(Real.sqrt n) : ℂ)^2 * ↑(firstShape n) := by ring
      _ = _ := by rw [hsc]
  calc
    _ = ((-Complex.I) * Complex.I) *
        ((↑(secondStrength * Real.sqrt n) : ℂ) * ↑(firstStrength * Real.sqrt n * firstShape n)) *
        untranslatedSecondShape n *
        (Complex.exp ((-(rapidity * n) : ℝ) * Complex.I) *
          Complex.exp (Complex.I * (rapidity : ℂ) * m * n)) := by ring
    _ = _ := by rw [hc, neg_mul, ← pow_two, Complex.I_sq, neg_neg, one_mul, mixedCore]

theorem modePrefactor_eq_exp (b a : ℕ → ℂ) (N : ℕ) :
    modePrefactor b a N =
      (↑(Real.exp (-(modeIntensity a N + modeIntensity b N) / 2)) : ℂ) := by
  rw [modePrefactor, modeIntensity, modeIntensity]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  rw [Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [normal, normal, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring





private lemma enlarge_contains {I J : Interval} {x : ℝ} (hx : I.Contains x)
    (hl : J.lo ≤ I.lo) (hu : I.hi ≤ J.hi) : J.Contains x :=
  ⟨Interval.lower_le_of_contains hx hl, Interval.le_upper_of_contains hx hu⟩

def binaryPower (I : ComplexInterval) : ℕ → ℕ → ComplexInterval
  | 0, _ => ComplexInterval.point 1 0
  | bits + 1, e =>
      let h := binaryPower I bits (e / 2)
      let evenPart := h.mul h
      if e % 2 = 0 then evenPart else evenPart.mul I

theorem binaryPower_contains {I : ComplexInterval} {z : ℂ} (hz : I.Contains z)
    (bits e : ℕ) (he : e < 2 ^ bits) : (binaryPower I bits e).Contains (z ^ e) := by
  induction bits generalizing e with
  | zero =>
      have hz' : e = 0 := by simpa using he
      subst e
      simpa only [binaryPower, ComplexInterval.pow] using ComplexInterval.pow_contains hz 0
  | succ bits ih =>
      rw [pow_succ] at he
      have hq : e/2 < 2 ^ bits := by omega
      have hp := ih _ hq
      have hdouble := ComplexInterval.mul_contains hp hp
      simp only [binaryPower]
      have hdiv := Nat.div_add_mod e 2
      by_cases hev : e%2 = 0
      · have heq : z^(e/2)*z^(e/2) = z^e := by rw [← pow_add]; congr 1; omega
        simp only [if_pos hev]
        simpa only [heq] using hdouble
      · have heq : z^(e/2)*z^(e/2)*z = z^e := by
          rw [← pow_add, ← pow_succ]
          congr 1
          omega
        simp only [if_neg hev]
        simpa only [heq] using ComplexInterval.mul_contains hdouble hz

def sincStep : ComplexInterval :=
  ⟨⟨9995117584851 / 10^13, 9995117584852 / 10^13⟩,
   ⟨312449139853 / 10^13, 312449139854 / 10^13⟩⟩

private theorem sincStep_contains :
    sincStep.Contains (Complex.exp ((↑(1/32 : ℝ) : ℂ) * Complex.I)) := by
  have hz : (Interval.point (1/32)).Contains (1/32 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using Interval.point_contains (1/32)
  have h := ComplexInterval.unitPhase_contains hz 0 (terms := 18) (by decide) (by norm_num)
  exact ⟨enlarge_contains h.1 (by decide +kernel) (by decide +kernel),
    enlarge_contains h.2 (by decide +kernel) (by decide +kernel)⟩

def sincPhase (n : ℕ) : ComplexInterval := binaryPower sincStep 8 n

lemma sincPhase_contains (n : ℕ) (hn : n ≤ 160) :
    (sincPhase n).re.Contains (Real.cos ((n : ℝ)/32)) ∧
    (sincPhase n).im.Contains (Real.sin ((n : ℝ)/32)) := by
  have hlt : n < (2 : ℕ)^8 := by norm_num; omega
  have h := binaryPower_contains sincStep_contains 8 n hlt
  rw [← Complex.exp_nat_mul, show (n : ℂ) * ((↑(1/32 : ℝ) : ℂ) * Complex.I) =
      (↑((n : ℝ)/32) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  simpa only [ComplexInterval.Contains, sincPhase, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add] using h

def firstShapeInterval (n : ℕ) : Interval :=
  ((sincPhase n).im.mul (Interval.point (32 / (n : ℚ)))).pow 8

theorem firstShape_contains (n : ℕ) (hp : 0 < n) (hn : n ≤ 160) :
    (firstShapeInterval n).Contains (firstShape n) := by
  have h := Interval.mul_contains (sincPhase_contains n hn).2
    (Interval.point_contains (32 / (n : ℚ)))
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [firstShape]
  apply Interval.pow_contains
  convert h using 1
  push_cast
  field_simp

def positiveVerticalExp : Interval := Interval.expSmall (Interval.point (1/32)) 18
def negativeVerticalExp : Interval := Interval.expSmall (Interval.point (-1/32)) 18
def verticalCosh : Interval := ⟨10004883209877 / 10^13, 10004883209878 / 10^13⟩
def verticalSinh : Interval := ⟨312550865113 / 10^13, 312550865114 / 10^13⟩

private lemma verticalExp_contains :
    positiveVerticalExp.Contains (Real.exp (1/32)) ∧
      negativeVerticalExp.Contains (Real.exp (-1/32)) := by
  constructor
  · simpa only [positiveVerticalExp, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      Interval.expSmall_contains (Interval.point_contains (1/32)) (by norm_num) (by decide : 0 < 18)
  · simpa only [negativeVerticalExp, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_neg] using
      Interval.expSmall_contains (Interval.point_contains (-1/32)) (by norm_num) (by decide : 0 < 18)

private lemma verticalCosh_contains : verticalCosh.Contains (Real.cosh (1/32)) := by
  apply enlarge_contains (I := (positiveVerticalExp.add negativeVerticalExp).mul (Interval.point (1/2)))
  · simpa only [Real.cosh_eq, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_inv, div_eq_mul_inv, one_mul, neg_mul, neg_one_mul] using Interval.mul_contains
      (Interval.add_contains verticalExp_contains.1 verticalExp_contains.2)
      (Interval.point_contains (1/2))
  · decide +kernel
  · decide +kernel

private lemma verticalSinh_contains : verticalSinh.Contains (Real.sinh (1/32)) := by
  apply enlarge_contains (I := (positiveVerticalExp.sub negativeVerticalExp).mul (Interval.point (1/2)))
  · simpa only [Real.sinh_eq, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_inv, div_eq_mul_inv, one_mul, neg_mul, neg_one_mul] using Interval.mul_contains
      (Interval.sub_contains verticalExp_contains.1 verticalExp_contains.2)
      (Interval.point_contains (1/2))
  · decide +kernel
  · decide +kernel

private lemma verticalArgument_eq (n : ℕ) :
    verticalArgument n = ((n : ℝ)/32 : ℝ) - ((1/32 : ℝ) : ℂ) * Complex.I := by
  unfold verticalArgument
  push_cast
  ring

def verticalSin (n : ℕ) : ComplexInterval :=
  ⟨(sincPhase n).im.mul verticalCosh, ((sincPhase n).re.mul verticalSinh).neg⟩

private lemma verticalSin_contains (n : ℕ) (hn : n ≤ 160) :
    (verticalSin n).Contains (Complex.sin (verticalArgument n)) := by
  rw [verticalArgument_eq, Complex.sin_sub, Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simpa only [ComplexInterval.Contains, verticalSin, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
    zero_mul, sub_zero, mul_one, add_zero, zero_add, zero_sub] using
    And.intro (Interval.mul_contains (sincPhase_contains n hn).2 verticalCosh_contains)
      (Interval.neg_contains (Interval.mul_contains (sincPhase_contains n hn).1 verticalSinh_contains))

def verticalInverse (n : ℕ) : ComplexInterval :=
  ComplexInterval.point (32 * n / ((n : ℚ)^2 + 1)) (32 / ((n : ℚ)^2 + 1))

private lemma verticalInverse_contains (n : ℕ) :
    (verticalInverse n).Contains (verticalArgument n)⁻¹ := by
  have h := ComplexInterval.point_contains (32 * n / ((n : ℚ)^2 + 1)) (32 / ((n : ℚ)^2 + 1))
  convert h using 1 <;> try rfl
  rw [← one_div, verticalArgument_eq]
  apply Complex.ext
  · simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    field_simp
  · simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    field_simp

def secondCoreInterval (n : ℕ) : ComplexInterval :=
  (ComplexInterval.point (1/2) ((n : ℚ)/2)).mul
    (((verticalSin n).mul (verticalInverse n)).pow 8)

theorem secondCore_contains (n : ℕ) (hn : n ≤ 160) :
    (secondCoreInterval n).Contains (untranslatedSecondShape n) := by
  have hscale : (ComplexInterval.point (1/2) ((n : ℚ)/2)).Contains
      ((1 + Complex.I * n) / 2) := by
    convert ComplexInterval.point_contains (1/2) ((n : ℚ)/2) using 1
    apply Complex.ext
    · norm_num [Complex.div_re, Complex.mul_re, Complex.normSq_apply]
    · norm_num [Complex.div_im, Complex.mul_im, Complex.normSq_apply]
  simpa only [secondCoreInterval, untranslatedSecondShape, div_eq_mul_inv] using
    ComplexInterval.mul_contains hscale (ComplexInterval.pow_contains (ComplexInterval.mul_contains
      (verticalSin_contains n hn) (verticalInverse_contains n)) 8)

def firstIntensityInterval (n : ℕ) : Interval :=
  (Interval.point ((3/100 : ℚ)^2 * n)).mul ((firstShapeInterval n).pow 2)

def secondIntensityInterval (n : ℕ) : Interval :=
  (Interval.point ((3/1000 : ℚ)^2 * n)).mul (secondCoreInterval n).normSq

theorem firstIntensity_contains (n : ℕ) (hp : 0 < n) (hn : n ≤ 160) :
    (firstIntensityInterval n).Contains (Complex.normSq (firstDisplacement n)) := by
  rw [intensity_first_exact, firstIntensity]
  have hcoeff : (↑((3/100 : ℚ)^2 * (n : ℚ)) : ℝ) = firstStrength ^ 2 * n := by
    push_cast
    rfl
  rw [← hcoeff]
  exact Interval.mul_contains (Interval.point_contains ((3/100 : ℚ)^2 * n))
    (Interval.pow_contains (firstShape_contains n hp hn) 2)

theorem secondIntensity_contains (n : ℕ) (hn : n ≤ 160) :
    (secondIntensityInterval n).Contains (Complex.normSq (secondDisplacement n)) := by
  rw [intensity_second_exact, secondIntensity]
  have hcoeff : (↑((3/1000 : ℚ)^2 * (n : ℚ)) : ℝ) = secondStrength ^ 2 * n := by
    push_cast
    rfl
  rw [← hcoeff]
  exact Interval.mul_contains (Interval.point_contains ((3/1000 : ℚ)^2 * n))
    (ComplexInterval.normSq_contains (secondCore_contains n hn))






def boostedModeInterval (n : ℕ) : ComplexInterval :=
  let c := (Interval.point (3/100 * (3/1000) * (n : ℚ))).mul (firstShapeInterval n)
  (ComplexInterval.ofReal c).mul (secondCoreInterval n)

theorem boostedMode_contains (n : ℕ) (hp : 0 < n) (hn : n ≤ 160) :
    (boostedModeInterval n).Contains (mixedCore n) := by
  have hc : (↑(3/100 * (3/1000) * (n : ℚ)) : ℝ) = firstStrength * secondStrength * n := by
    push_cast
    rfl
  unfold boostedModeInterval mixedCore
  rw [← hc]
  exact ComplexInterval.mul_contains (ComplexInterval.ofReal_contains
    (Interval.mul_contains (Interval.point_contains (3/100 * (3/1000) * (n : ℚ)))
      (firstShape_contains n hp hn))) (secondCore_contains n hn)

private lemma rapidity_abs_le : |rapidity| ≤ 7/10 := by
  apply (Interval.abs_le_absUpper Interval.logTwo_contains).trans
  have h : ((Interval.logTwo.absUpper : ℚ) : ℝ) ≤ ((7/10 : ℚ) : ℝ) :=
    Rat.cast_le.mpr (by decide +kernel)
  simpa only [Rat.cast_div, Rat.cast_ofNat] using h

def neutralStep : ComplexInterval :=
  ⟨⟨7692389013639 / 10^13, 7692389013641 / 10^13⟩,
   ⟨-6389612763138 / 10^13, -6389612763135 / 10^13⟩⟩

private theorem neutralStep_contains :
    neutralStep.Contains (Complex.exp (((-rapidity : ℝ) : ℂ) * Complex.I)) := by
  have hi := Interval.neg_contains Interval.logTwo_contains
  have hu : |-rapidity| ≤ (2 ^ 0 : ℕ) := by
    rw [abs_neg]
    exact rapidity_abs_le.trans (by norm_num)
  have h := ComplexInterval.unitPhase_contains hi 0 (terms := 18) (by decide) hu
  exact ⟨enlarge_contains h.1 (by decide +kernel) (by decide +kernel),
    enlarge_contains h.2 (by decide +kernel) (by decide +kernel)⟩

def neutralPhaseInterval (n : ℕ) : ComplexInterval := binaryPower neutralStep 8 n

theorem neutralPhase_contains (n : ℕ) (hn : n ≤ 160) :
    (neutralPhaseInterval n).Contains (Complex.exp ((-(rapidity * n) : ℝ) * Complex.I)) := by
  have hlt : n < (2 : ℕ)^8 := by norm_num; omega
  have h := binaryPower_contains neutralStep_contains 8 n hlt
  rw [← Complex.exp_nat_mul, show (n : ℂ) * (((-rapidity : ℝ) : ℂ) * Complex.I) =
    ((-(rapidity * n) : ℝ) : ℂ) * Complex.I by push_cast; ring] at h
  exact h

















def clockStep : ComplexInterval :=
  ⟨⟨9405421046832 / 10^13, 9405421046833 / 10^13⟩,
   ⟨3396771251026 / 10^13, 3396771251027 / 10^13⟩⟩

private theorem clockStep_contains :
    clockStep.Contains (Complex.exp ((↑(rapidity/2) : ℂ) * Complex.I)) := by
  have hi : (Interval.logTwo.mul (Interval.point (1/2))).Contains (rapidity/2) := by
    simpa only [rapidity, div_eq_mul_inv, one_mul, Rat.cast_div, Rat.cast_inv, Rat.cast_one, Rat.cast_ofNat]
      using Interval.mul_contains Interval.logTwo_contains (Interval.point_contains (1/2))
  have hu : |rapidity/2| ≤ (2 ^ 0 : ℕ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    norm_num
    linarith [rapidity_abs_le]
  have h := ComplexInterval.unitPhase_contains hi 0 (terms := 18) (by decide) hu
  exact ⟨enlarge_contains h.1 (by decide +kernel) (by decide +kernel),
    enlarge_contains h.2 (by decide +kernel) (by decide +kernel)⟩

def clockWeightInterval (n : ℕ) : Interval :=
  if 16 < n then (((binaryPower clockStep 8 n).im).abs).mul (Interval.point 2)
  else Interval.point 0

theorem clockWeight_contains (n : ℕ) (hn : n ≤ 160) :
    (clockWeightInterval n).Contains (clockWeight rapidity n) := by
  rw [clockWeightInterval, clockWeight_formula]
  split
  · have hlt : n < (2 : ℕ)^8 := by norm_num; omega
    have h := binaryPower_contains clockStep_contains 8 n hlt
    rw [← Complex.exp_nat_mul, show (n : ℂ) * ((↑(rapidity / 2) : ℂ) * Complex.I) =
        (↑(rapidity * n / 2) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    have hs : (binaryPower clockStep 8 n).im.Contains (Real.sin (rapidity * n / 2)) := by
      simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add] using h.2
    simpa only [Rat.cast_ofNat, mul_comm (2 : ℝ)] using
      Interval.mul_contains (Interval.abs_contains hs) (Interval.point_contains 2)
  · simpa only [Rat.cast_zero] using Interval.point_contains 0





/-- The undamped single-particle contribution to the moment at cutoff 160. -/
noncomputable def singleWeighted (a : ℕ → ℂ) : ℝ :=
  ∑ i ∈ Finset.range 160, Complex.normSq (a (i+1)) * clockWeight rapidity (i+1)





def realSinhInterval (I : Interval) : Interval :=
  ((I.expSmall 18).sub (I.neg.expSmall 18)).mul (Interval.point (1/2))

lemma realSinh_contains {I : Interval} {x : ℝ} (hx : I.Contains x) (hunit : |x| ≤ 1) :
    (realSinhInterval I).Contains (Real.sinh x) := by
  have hneg : |-x| ≤ 1 := by simpa only [abs_neg] using hunit
  simpa only [realSinhInterval, Real.sinh_eq, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    Rat.cast_inv, div_eq_mul_inv, one_mul] using Interval.mul_contains (Interval.sub_contains
    (Interval.expSmall_contains hx hunit (by decide : 0 < 18))
    (Interval.expSmall_contains (Interval.neg_contains hx) hneg (by decide : 0 < 18)))
    (Interval.point_contains (1/2))

def momentUpperInterval (intensity weighted : Interval) : Interval :=
  (intensity.neg.expSmall 18).mul
    (weighted.add (((realSinhInterval intensity).sub intensity).mul (Interval.point 2)))

theorem momentUpper_contains {I J : Interval} {lam S : ℝ} (hlam : I.Contains lam) (hS : J.Contains S)
    (hu : |lam| ≤ 1) :
    (momentUpperInterval I J).Contains (Real.exp (-lam) * (S + 2 * (Real.sinh lam - lam))) := by
  have he := Interval.expSmall_contains (Interval.neg_contains hlam) (by simpa only [abs_neg] using hu)
    (by decide : 0 < 18)
  simpa only [momentUpperInterval, Rat.cast_ofNat, mul_comm (2 : ℝ)] using
    Interval.mul_contains he (Interval.add_contains hS (Interval.mul_contains
      (Interval.sub_contains (realSinh_contains hlam hu) hlam) (Interval.point_contains 2)))

def normalizerInput (I J : Interval) : Interval :=
  ((I.add J).neg).mul (Interval.point (1/2))

private lemma normalizerInput_contains {I J : Interval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) :
    (normalizerInput I J).Contains (-(x+y)/2) := by
  simpa only [normalizerInput, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_inv,
    div_eq_mul_inv, one_mul] using Interval.mul_contains (Interval.neg_contains (Interval.add_contains hx hy))
    (Interval.point_contains (1/2))

def complexSinhInterval (I : ComplexInterval) : ComplexInterval :=
  ((I.expSmall 18).sub (I.neg.expSmall 18)).scale (1/2)

private lemma complexSinh_contains {I : ComplexInterval} {z : ℂ} (hz : I.Contains z) (hu : ‖z‖ ≤ 1) :
    (complexSinhInterval I).Contains (Complex.sinh z) := by
  have hnu : ‖-z‖ ≤ 1 := by simpa only [norm_neg] using hu
  simpa only [complexSinhInterval, Complex.sinh, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    ← Complex.ofReal_ratCast, Complex.ofReal_inv, Complex.ofReal_ofNat, Rat.cast_inv,
    div_eq_mul_inv, one_mul] using ComplexInterval.scale_contains
    (ComplexInterval.sub_contains (ComplexInterval.expSmall_contains hz hu (by decide : 0 < 18))
      (ComplexInterval.expSmall_contains (ComplexInterval.neg_contains hz) hnu (by decide : 0 < 18))) (1/2)

def overlapInterval (I J : Interval) (Z : ComplexInterval) : ComplexInterval :=
  (ComplexInterval.ofReal ((normalizerInput I J).expSmall 18)).mul (complexSinhInterval Z)

theorem overlap_contains {I J : Interval} {Z : ComplexInterval} {x y : ℝ} {z : ℂ}
    (hx : I.Contains x) (hy : J.Contains y) (hz : Z.Contains z)
    (hxy : |-(x+y)/2| ≤ 1) (hzn : ‖z‖ ≤ 1) :
    (overlapInterval I J Z).Contains ((↑(Real.exp (-(x+y)/2)) : ℂ) * Complex.sinh z) :=
  ComplexInterval.mul_contains (ComplexInterval.ofReal_contains
    (Interval.expSmall_contains (normalizerInput_contains hx hy) hxy (by decide))) (complexSinh_contains hz hzn)

end Arithmetic
end Solve538Fourier

end

section

open BigOperators
noncomputable section
namespace Solve538Fourier

set_option allowUnsafeReducibility true in
attribute [local reducible] Occupations

/-- The occupation vector with every retained mode in its vacuum. -/
def vacuumOccupation : (N : ℕ) → Occupations N
  | 0 => PUnit.unit
  | N + 1 => (vacuumOccupation N, 0)

lemma count_zero_iff_vacuum : ∀ (N : ℕ) (k : Occupations N),
    particleCount N k = 0 ↔ k = vacuumOccupation N
  | 0, k => by
      exact ⟨fun _ => @Subsingleton.elim PUnit inferInstance _ _, fun _ => rfl⟩
  | N + 1, (k,j) => by
      change particleCount N k + j = 0 ↔ (k,j) = (vacuumOccupation N, 0)
      rw [Nat.add_eq_zero_iff, count_zero_iff_vacuum N k, Prod.mk.injEq]

lemma vacuum_energy : ∀ N : ℕ, occupationEnergy N (vacuumOccupation N) = 0
  | 0 => rfl
  | N+1 => by simp [vacuumOccupation, occupationEnergy, vacuum_energy N]

lemma vacuum_mass (w : ℕ → ℝ) : ∀ N : ℕ, occupationMass w N (vacuumOccupation N) = 1
  | 0 => rfl
  | N+1 => by
      change occupationMass w N (vacuumOccupation N) * (w (N+1)^0 / (Nat.factorial 0 : ℝ)) = 1
      simp [vacuum_mass w N]

def highestParticle (N : ℕ) : Occupations (N+1) := (vacuumOccupation N, 1)

/-- The configurations in which precisely one retained mode has one quantum. -/
def oneParticleConfigurations : (N : ℕ) → Finset (Occupations N)
  | 0 => ∅
  | N+1 => ((oneParticleConfigurations N).map (appendOccupation N 0)) ∪ {highestParticle N}

lemma mem_oneParticleConfigurations (N : ℕ) (k : Occupations N) :
    k ∈ oneParticleConfigurations N ↔ particleCount N k = 1 := by
  induction N with
  | zero => simp [oneParticleConfigurations, particleCount]
  | succ N ih =>
      change k ∈ _ ↔ particleCount N k.1 + k.2 = 1
      rcases k with ⟨u,j⟩
      rw [oneParticleConfigurations, Finset.mem_union, Finset.mem_singleton, Finset.mem_map]
      change ( (∃ k, k ∈ oneParticleConfigurations N ∧ ((k,0) : Occupations (N+1)) = (u,j))
        ∨ ((u,j) : Occupations (N+1)) = (vacuumOccupation N,1)) ↔ _
      simp only [Prod.mk.injEq, ih]
      constructor
      · rintro (⟨_, h, rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · simpa using h
        · simp [(count_zero_iff_vacuum N _).mpr rfl]
      · intro h
        by_cases hj : j = 0
        · subst j
          exact Or.inl ⟨u, by simpa using h, rfl, rfl⟩
        · exact Or.inr ⟨(count_zero_iff_vacuum N _).mp (by omega), by omega⟩

theorem oneParticle_weighted_mass (w g : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ oneParticleConfigurations N, occupationMass w N k * g (occupationEnergy N k)) =
      ∑ i ∈ Finset.range N, w (i+1) * g (i+1) := by
  induction N with
  | zero => simp [oneParticleConfigurations]
  | succ N ih =>
      rw [oneParticleConfigurations, Finset.sum_union, Finset.sum_map, Finset.sum_singleton,
        Finset.sum_range_succ]
      · have hm (k : Occupations N) :
            occupationMass w (N+1) (k, 0) = occupationMass w N k := by
          change occupationMass w N k * ((w (N+1))^0 / (Nat.factorial 0 : ℝ)) = _
          simp
        have hm' : occupationMass w (N+1) (highestParticle N) = w (N+1) := by
          change occupationMass w N (vacuumOccupation N) * ((w (N+1))^1 / (Nat.factorial 1 : ℝ)) = _
          simp [vacuum_mass]
        change (∑ k ∈ oneParticleConfigurations N,
          occupationMass w (N+1) (k,0) * g (occupationEnergy N k + (N+1)*0)) +
          occupationMass w (N+1) (highestParticle N) *
            g (occupationEnergy N (vacuumOccupation N) + (N+1)*1) = _
        simp only [hm, hm', Nat.mul_zero, Nat.mul_one, Nat.add_zero, vacuum_energy, Nat.zero_add]
        exact congrArg (· + w (N + 1) * g (N + 1)) ih
      · apply Finset.disjoint_left.mpr
        intro k hk hk'
        obtain ⟨u, _, hu⟩ := Finset.mem_map.mp hk
        have heq := hu.trans (Finset.mem_singleton.mp hk')
        exact Nat.zero_ne_one (congrArg Prod.snd heq)

theorem oneParticle_weighted_probability (a : ℕ → ℂ) (g : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ oneParticleConfigurations N, probability a N k * g (occupationEnergy N k)) =
      Real.exp (-(modeIntensity a N)) *
        (∑ i ∈ Finset.range N, Complex.normSq (a (i+1)) * g (i+1)) := by
  calc
    _ = ∑ k ∈ oneParticleConfigurations N,
        Real.exp (-(modeIntensity a N)) *
          (occupationMass (Complex.normSq ∘ a) N k * g (occupationEnergy N k)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [probability_occupation_mass, (mem_oneParticleConfigurations N k).mp hk, if_pos odd_one]
      ring
    _ = _ := by rw [← Finset.mul_sum, oneParticle_weighted_mass]; rfl

lemma weightedProbability_summable (a : ℕ → ℂ) (N : ℕ) (g : ℕ → ℝ)
    (hg : ∀ e, 0 ≤ g e ∧ g e ≤ 2) :
    Summable (fun k : Occupations N => probability a N k * g (occupationEnergy N k)) := by
  apply Summable.of_nonneg_of_le _ _ ((probability_total a N).summable.mul_right 2)
  · intro k
    exact mul_nonneg (sq_nonneg _) (hg _).1
  · intro k
    exact mul_le_mul_of_nonneg_left (hg _).2 (sq_nonneg _)

/-- Sum the single-particle terms exactly and bound every omitted configuration
by twice its probability. This also bounds the energy tail, since every
single particle has energy at most the highest retained mode. -/
theorem weightedProbability_single_upper (a : ℕ → ℂ) (N : ℕ) (g : ℕ → ℝ)
    (hg : ∀ e, 0 ≤ g e ∧ g e ≤ 2) :
    (∑' k : Occupations N, probability a N k * g (occupationEnergy N k)) ≤
      Real.exp (-(modeIntensity a N)) *
        ((∑ i ∈ Finset.range N, Complex.normSq (a (i+1)) * g (i+1)) +
          2 * (Real.sinh (modeIntensity a N) - modeIntensity a N)) := by
  let remainder (e : ℕ) := 2 - g e
  have hr (e : ℕ) : 0 ≤ remainder e ∧ remainder e ≤ 2 :=
    ⟨sub_nonneg.mpr (hg e).2, sub_le_self _ (hg e).1⟩
  have h := (weightedProbability_summable a N remainder hr).sum_le_tsum
    (oneParticleConfigurations N) (fun _ _ => mul_nonneg (sq_nonneg _) (hr _).1)
  change (∑ k ∈ oneParticleConfigurations N, probability a N k * remainder (occupationEnergy N k)) ≤
    (∑' k : Occupations N, probability a N k * remainder (occupationEnergy N k)) at h
  rw [oneParticle_weighted_probability] at h
  have hfin :
      (∑ i ∈ Finset.range N, Complex.normSq (a (i+1)) * remainder (i+1)) =
        2 * modeIntensity a N -
          (∑ i ∈ Finset.range N, Complex.normSq (a (i+1)) * g (i+1)) := by
    simp only [remainder, mul_sub, Finset.sum_sub_distrib, mul_comm _ (2 : ℝ),
      ← Finset.mul_sum, modeIntensity]
  have ht :
      (∑' k : Occupations N, probability a N k * remainder (occupationEnergy N k)) =
        2 * totalOddMass a N -
          (∑' k : Occupations N, probability a N k * g (occupationEnergy N k)) := by
    simp only [remainder, mul_sub]
    rw [((probability_total a N).summable.mul_right 2).tsum_sub
        (weightedProbability_summable a N g hg), tsum_mul_right, (probability_total a N).tsum_eq]
    ring
  rw [hfin, ht, totalOddMass] at h
  linarith only [h]

theorem clockMoment_single_upper (a : ℕ → ℂ) (η : ℝ) (N : ℕ) :
    clockMoment a η N ≤ Real.exp (-(modeIntensity a N)) *
      ((∑ i ∈ Finset.range N, Complex.normSq (a (i+1)) * clockWeight η (i+1)) +
        2 * (Real.sinh (modeIntensity a N) - modeIntensity a N)) :=
  weightedProbability_single_upper a N (clockWeight η)
    (fun e => ⟨clockWeight_nonneg η e, clockWeight_le_two η e⟩)



end Solve538Fourier

end
end

section

open BigOperators Filter Topology
noncomputable section
namespace Solve538Fourier

lemma modeIntensity_nonneg (a : ℕ → ℂ) (N : ℕ) : 0 ≤ modeIntensity a N :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

lemma modeIntensity_add (a : ℕ → ℂ) (N K : ℕ) :
    modeIntensity a (N + K) = modeIntensity a N +
      ∑ i ∈ Finset.range K, Complex.normSq (a (N+i+1)) :=
  Finset.sum_range_add _ _ _

lemma modeIntensity_succ (a : ℕ → ℂ) (N : ℕ) :
    modeIntensity a (N+1) = modeIntensity a N + Complex.normSq (a (N+1)) :=
  Finset.sum_range_succ _ _

lemma probability_append_vacuum (a : ℕ → ℂ) (N : ℕ) (k : Occupations N) :
    probability a (N+1) (appendOccupation N 0 k) =
      Real.exp (-Complex.normSq (a (N+1))) * probability a N k := by
  rw [probability_occupation_mass, probability_occupation_mass]
  have hp : particleCount (N+1) (appendOccupation N 0 k) = particleCount N k := by
    change particleCount N k + 0 = _
    simp
  have hm : occupationMass (Complex.normSq ∘ a) (N+1) (appendOccupation N 0 k) =
      occupationMass (Complex.normSq ∘ a) N k := by
    change occupationMass (Complex.normSq ∘ a) N k * ((Complex.normSq (a (N+1)))^0 / (Nat.factorial 0 : ℝ)) = _
    simp
  rw [hp, hm, modeIntensity_succ, neg_add, Real.exp_add]
  split <;> ring

lemma weighted_vacuum_mono (a : ℕ → ℂ) (N : ℕ) (g : ℕ → ℝ)
    (hg : ∀ e, 0 ≤ g e ∧ g e ≤ 2) :
    Real.exp (-Complex.normSq (a (N+1))) *
      (∑' k : Occupations N, probability a N k * g (occupationEnergy N k)) ≤
    ∑' k : Occupations (N+1), probability a (N+1) k * g (occupationEnergy (N+1) k) := by
  let e := appendOccupation N 0
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum_of_inj e e.injective (fun c _ => mul_nonneg (sq_nonneg _) (hg _).1)
    ?_ ((weightedProbability_summable a N g hg).mul_left _) (weightedProbability_summable a (N+1) g hg)
  intro k
  have he : occupationEnergy (N+1) (e k) = occupationEnergy N k := by
    change occupationEnergy N k + (N+1)*0 = _
    simp
  change _ ≤ probability a (N+1) (appendOccupation N 0 k) * g (occupationEnergy (N+1) (e k))
  rw [probability_append_vacuum, he, mul_assoc]

theorem totalOddMass_closed (a : ℕ → ℂ) (N : ℕ) :
    totalOddMass a N = (1 - Real.exp (-2 * modeIntensity a N))/2 := by
  rw [totalOddMass, Real.sinh_eq, ← mul_div_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero]
  congr 2
  ring

lemma totalOddMass_le_one (a : ℕ → ℂ) (N : ℕ) : totalOddMass a N ≤ 1 := by
  rw [totalOddMass_closed]
  linarith [Real.exp_pos (-2 * modeIntensity a N)]

lemma newMode_odd_mass_le (a : ℕ → ℂ) (N : ℕ) :
    totalOddMass a (N+1) - Real.exp (-Complex.normSq (a (N+1))) * totalOddMass a N ≤
      1 - Real.exp (-Complex.normSq (a (N+1))) := by
  let w := Complex.normSq (a (N+1))
  let lam := modeIntensity a N
  rw [totalOddMass_closed, totalOddMass_closed, modeIntensity_succ]
  change (1 - Real.exp (-2 * (lam + w)))/2 - Real.exp (-w) *
    ((1 - Real.exp (-2 * lam))/2) ≤ 1 - Real.exp (-w)
  have hRewrite :
      (1 - Real.exp (-2 * (lam + w)))/2 - Real.exp (-w) * ((1 - Real.exp (-2 * lam))/2) =
      (1 - Real.exp (-w)) * ((1 + Real.exp (-2 * lam - w))/2) := by
    rw [show -2 * (lam + w) = (-2*lam-w) + -w by ring, Real.exp_add,
      sub_eq_add_neg (-2*lam) w, Real.exp_add]
    ring
  rw [hRewrite]
  have hW : Real.exp (-w) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Complex.normSq_nonneg _))
  have hlam : 0 ≤ lam := modeIntensity_nonneg _ _
  have hE : Real.exp (-2 * lam - w) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [show 0 ≤ w from Complex.normSq_nonneg _])
  exact mul_le_of_le_one_right (sub_nonneg.mpr hW) (by linarith)

lemma clockMoment_nonnegative (a : ℕ → ℂ) (eta : ℝ) (N : ℕ) : 0 ≤ clockMoment a eta N :=
  tsum_nonneg (fun _ => mul_nonneg (sq_nonneg _) (clockWeight_nonneg _ _))

lemma clockMoment_le_twice_mass (a : ℕ → ℂ) (eta : ℝ) (N : ℕ) :
    clockMoment a eta N ≤ 2 * totalOddMass a N := by
  have hG (e : ℕ) : 0 ≤ clockWeight eta e ∧ clockWeight eta e ≤ 2 :=
    ⟨clockWeight_nonneg _ _, clockWeight_le_two _ _⟩
  unfold clockMoment
  calc
    _ ≤ ∑' k, probability a N k * 2 :=
      (weightedProbability_summable a N _ hG).tsum_le_tsum
        (fun _ => mul_le_mul_of_nonneg_left (clockWeight_le_two _ _) (sq_nonneg _))
        ((probability_total a N).summable.mul_right 2)
    _ = _ := by rw [tsum_mul_right, (probability_total a N).tsum_eq, mul_comm]

lemma complement_clock_sum (a : ℕ → ℂ) (eta : ℝ) (N : ℕ) :
    (∑' k : Occupations N, probability a N k * (2 - clockWeight eta (occupationEnergy N k))) =
      2 * totalOddMass a N - clockMoment a eta N := by
  have hG (e : ℕ) : 0 ≤ clockWeight eta e ∧ clockWeight eta e ≤ 2 :=
    ⟨clockWeight_nonneg _ _, clockWeight_le_two _ _⟩
  simp only [mul_sub]
  rw [((probability_total a N).summable.mul_right 2).tsum_sub
      (weightedProbability_summable a N _ hG), tsum_mul_right, (probability_total a N).tsum_eq,
    mul_comm (totalOddMass a N), clockMoment]

theorem clockMoment_succ_bound (a : ℕ → ℂ) (eta : ℝ) (N : ℕ) :
    |clockMoment a eta (N+1) - clockMoment a eta N| ≤ 2 * Complex.normSq (a (N+1)) := by
  let w := Complex.normSq (a (N+1))
  let d := Real.exp (-w)
  let old := clockMoment a eta N
  let new := clockMoment a eta (N+1)
  have hw : 0 ≤ w := Complex.normSq_nonneg _
  have hd : d ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw)
  have hd' : 1 - d ≤ w := by linarith [Real.add_one_le_exp (-w)]
  have hG (e : ℕ) : 0 ≤ clockWeight eta e ∧ clockWeight eta e ≤ 2 :=
    ⟨clockWeight_nonneg _ _, clockWeight_le_two _ _⟩
  have hmin : d * old ≤ new := weighted_vacuum_mono a N (clockWeight eta) hG
  have hmax := weighted_vacuum_mono a N (fun e => 2 - clockWeight eta e)
    (fun e => ⟨sub_nonneg.mpr (hG e).2, sub_le_self _ (hG e).1⟩)
  simp only [complement_clock_sum] at hmax
  have hmax' : new - d * old ≤ 2 * (totalOddMass a (N+1) - d * totalOddMass a N) := by
    change d * (2 * totalOddMass a N - old) ≤ 2 * totalOddMass a (N+1) - new at hmax
    linarith only [hmax]
  have hOld0 : 0 ≤ old := clockMoment_nonnegative _ _ _
  have hOld2 : old ≤ 2 := (clockMoment_le_twice_mass _ _ _).trans
    (by linarith [totalOddMass_le_one a N])
  have hOldDiff : (1 - d) * old ≤ 2 * w :=
    (mul_le_mul_of_nonneg_left hOld2 (sub_nonneg.mpr hd)).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hd' (show (0:ℝ) ≤ 2 by norm_num))
  change |new - old| ≤ 2*w
  rw [abs_le]
  constructor
  · linarith only [hmin, hOldDiff]
  · calc
      new - old ≤ new - d * old := sub_le_sub_left (mul_le_of_le_one_left hOld0 hd) _
      _ ≤ 2 * (totalOddMass a (N+1) - d * totalOddMass a N) := hmax'
      _ ≤ 2 * w := mul_le_mul_of_nonneg_left ((newMode_odd_mass_le a N).trans hd') (by norm_num)

theorem clockMoment_fourier_bound (a : ℕ → ℂ) (eta : ℝ) (N K : ℕ) :
    |clockMoment a eta (N+K) - clockMoment a eta N| ≤
      2 * (∑ i ∈ Finset.range K, Complex.normSq (a (N+i+1))) := by
  induction K with
  | zero => simp
  | succ K ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h := abs_add_le (clockMoment a eta (N+K+1) - clockMoment a eta (N+K))
        (clockMoment a eta (N+K) - clockMoment a eta N)
      rw [sub_add_sub_cancel] at h
      exact h.trans (add_le_add (clockMoment_succ_bound a eta (N+K)) ih) |>.trans_eq (add_comm _ _)


def boostCorrelation (b a : ℕ → ℂ) (eta : ℝ) (m N : ℕ) : ℂ :=
  modeExponent b a (fun i => Complex.exp (Complex.I * (eta : ℂ) * m * i)) N

private lemma boost_correlation_term_bound (b a : ℕ → ℂ) (eta : ℝ) (m n : ℕ) :
    ‖star (b n) * Complex.exp (Complex.I * (eta : ℂ) * m * n) * a n‖ ≤
      (Complex.normSq (a n) + Complex.normSq (b n))/2 := by
  have h : Complex.I * (eta : ℂ) * m * n = (↑(eta * m * n) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  change ‖(starRingEnd ℂ) (b n) * _ * a n‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  nlinarith [sq_nonneg (‖a n‖ - ‖b n‖)]

private lemma correlation_norm_le (b a : ℕ → ℂ) (eta : ℝ) (m N : ℕ) :
    ‖boostCorrelation b a eta m N‖ ≤ (modeIntensity a N + modeIntensity b N)/2 := by
  unfold boostCorrelation modeExponent
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range N, (Complex.normSq (a (i+1)) + Complex.normSq (b (i+1)))/2 :=
      Finset.sum_le_sum (fun _ _ => boost_correlation_term_bound b a eta m _)
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, modeIntensity, modeIntensity]

def appendedIntensity (a : ℕ → ℂ) (N K : ℕ) : ℝ :=
  ∑ i ∈ Finset.range K, Complex.normSq (a (N+i+1))

lemma appendedIntensity_nonneg (a : ℕ → ℂ) (N K : ℕ) : 0 ≤ appendedIntensity a N K :=
  Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)

lemma correlation_fourier_bound (b a : ℕ → ℂ) (eta : ℝ) (m N K : ℕ) :
    ‖boostCorrelation b a eta m (N+K) - boostCorrelation b a eta m N‖ ≤
      (appendedIntensity a N K + appendedIntensity b N K)/2 := by
  unfold boostCorrelation modeExponent
  rw [Finset.sum_range_add, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range K, (Complex.normSq (a (N+i+1)) + Complex.normSq (b (N+i+1)))/2 :=
      Finset.sum_le_sum (fun _ _ => boost_correlation_term_bound b a eta m _)
    _ = _ := by rw [← Finset.sum_div, Finset.sum_add_distrib, appendedIntensity, appendedIntensity]

private lemma exp_minus_one_bound {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := by
  simpa [Finset.sum_range_succ, mul_comm (2 : ℝ)] using Complex.exp_bound hz (n := 1) (by decide)

private lemma exp_norm_le_three {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.exp z‖ ≤ 3 := by
  have h := norm_add_le (Complex.exp z - 1) (1 : ℂ)
  rw [sub_add_cancel, norm_one] at h
  linarith only [h, exp_minus_one_bound hz, hz]

private lemma sinh_norm_le_two {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.sinh z‖ ≤ 2 := by
  have hneg : ‖-z‖ ≤ 1 := by simpa only [norm_neg] using hz
  have h := norm_sub_le (Complex.exp z - 1) (Complex.exp (-z) - 1)
  rw [sub_sub_sub_cancel_right] at h
  rw [Complex.sinh, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith only [h, exp_minus_one_bound hz, exp_minus_one_bound hneg, hz, norm_neg z]

private lemma exp_difference_bound {z w : ℂ} (hz : ‖z‖ ≤ 1) (hdelta : ‖w-z‖ ≤ 1) :
    ‖Complex.exp w - Complex.exp z‖ ≤ 6 * ‖w-z‖ := by
  rw [show Complex.exp w - Complex.exp z = Complex.exp z * (Complex.exp (w-z) - 1) by
    rw [mul_sub, ← Complex.exp_add, show z + (w-z) = w by abel, mul_one], norm_mul]
  have h := mul_le_mul (exp_norm_le_three hz) (exp_minus_one_bound hdelta) (norm_nonneg _) (by norm_num)
  linarith only [h]

private lemma sinh_difference_bound {z w : ℂ} (hz : ‖z‖ ≤ 1) (hdelta : ‖w-z‖ ≤ 1) :
    ‖Complex.sinh w - Complex.sinh z‖ ≤ 6 * ‖w-z‖ := by
  have hn : ‖-z‖ ≤ 1 := by simpa only [norm_neg] using hz
  have he : ‖-w - -z‖ = ‖w-z‖ := by rw [show -w - -z = -(w-z) by abel, norm_neg]
  have hd : ‖-w - -z‖ ≤ 1 := by rw [he]; exact hdelta
  have h := norm_sub_le (Complex.exp w - Complex.exp z) (Complex.exp (-w) - Complex.exp (-z))
  rw [Complex.sinh, Complex.sinh]
  rw [show (Complex.exp w - Complex.exp (-w)) / 2 - (Complex.exp z - Complex.exp (-z)) / 2 =
      ((Complex.exp w - Complex.exp z) - (Complex.exp (-w) - Complex.exp (-z))) / 2 by ring,
    norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith only [h, exp_difference_bound hz hdelta, exp_difference_bound hn hd, he]

theorem boostedOverlap_fourier_bound (b a : ℕ → ℂ) (eta : ℝ) (m N K : ℕ)
    (hsize : (modeIntensity a (N+K) + modeIntensity b (N+K))/2 ≤ 1) :
    ‖boostedOverlap b a eta m (N+K) - boostedOverlap b a eta m N‖ ≤
      4 * (appendedIntensity a N K + appendedIntensity b N K) := by
  let old := (modeIntensity a N + modeIntensity b N)/2
  let extra := (appendedIntensity a N K + appendedIntensity b N K)/2
  let new := (modeIntensity a (N+K) + modeIntensity b (N+K))/2
  let z := boostCorrelation b a eta m N
  let w := boostCorrelation b a eta m (N+K)
  have hInt : new = old + extra := by
    unfold new old extra appendedIntensity
    rw [modeIntensity_add, modeIntensity_add]
    ring
  have ho : 0 ≤ old := by
    dsimp [old]; linarith [modeIntensity_nonneg a N, modeIntensity_nonneg b N]
  have hx : 0 ≤ extra := by
    dsimp [extra]; linarith [appendedIntensity_nonneg a N K, appendedIntensity_nonneg b N K]
  have hz : ‖z‖ ≤ 1 := (correlation_norm_le b a eta m N).trans (by
    change new ≤ 1 at hsize
    change old ≤ 1
    linarith only [hInt, hsize, hx])
  have hdelta : ‖w-z‖ ≤ extra := correlation_fourier_bound b a eta m N K
  have hdelta1 : ‖w-z‖ ≤ 1 := hdelta.trans (by
    change new ≤ 1 at hsize
    linarith only [hInt, hsize, ho])
  have hEN : Real.exp (-new) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hInt, ho, hx])
  have hEO : Real.exp (-old) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ho])
  have hEX : Real.exp (-extra) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hx])
  have hE : |Real.exp (-new) - Real.exp (-old)| ≤ extra := by
    rw [hInt, neg_add, Real.exp_add, show Real.exp (-old) * Real.exp (-extra) - Real.exp (-old) =
      Real.exp (-old) * (Real.exp (-extra) - 1) by ring, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_nonpos (sub_nonpos.mpr hEX), neg_sub]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hEX) hEO).trans
      (by linarith [Real.add_one_le_exp (-extra)])
  rw [boosted_overlap, boosted_overlap, Arithmetic.modePrefactor_eq_exp, Arithmetic.modePrefactor_eq_exp]
  simp only [neg_div]
  change ‖(↑(Real.exp (-new)) : ℂ) * Complex.sinh w - (↑(Real.exp (-old)) : ℂ) * Complex.sinh z‖ ≤ _
  rw [show (↑(Real.exp (-new)) : ℂ) * Complex.sinh w - (↑(Real.exp (-old)) : ℂ) * Complex.sinh z =
      (↑(Real.exp (-new)) : ℂ) * (Complex.sinh w - Complex.sinh z) +
      (↑(Real.exp (-new) - Real.exp (-old)) : ℂ) * Complex.sinh z by push_cast; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  have h1 := mul_le_mul hEN (sinh_difference_bound hz hdelta1) (norm_nonneg _) zero_le_one
  have h2 := mul_le_mul hE (sinh_norm_le_two hz) (norm_nonneg _) hx
  change _ ≤ 4 * (appendedIntensity a N K + appendedIntensity b N K)
  linarith only [h1, h2, hdelta, show extra = (appendedIntensity a N K + appendedIntensity b N K)/2 by rfl]


private theorem intensity_summable_of_bound (a : ℕ → ℂ) (C : ℝ) (p : ℕ) (hp : 1 < p)
    (hb : ∀ n : ℕ, 0 < n → Complex.normSq (a n) ≤ C / (n : ℝ)^p) :
    Summable (fun n => Complex.normSq (a (n+1))) := by
  have h := (Real.summable_one_div_nat_pow.mpr hp).comp_injective Nat.succ_injective
  exact Summable.of_nonneg_of_le (fun _ => Complex.normSq_nonneg _)
    (fun n => by
      simpa only [Function.comp_apply, mul_one_div] using hb (n+1) (by omega))
    (h.mul_left C)

theorem first_intensity_summable : Summable (fun n => Complex.normSq (firstDisplacement (n+1))) :=
  intensity_summable_of_bound firstDisplacement _ 15 (by decide) first_intensity_bound

theorem second_intensity_summable : Summable (fun n => Complex.normSq (secondDisplacement (n+1))) :=
  intensity_summable_of_bound secondDisplacement
    (secondStrength ^ 2 * (32 * Real.cosh (1/32)) ^ 16 / 4) 13 (by decide)
    (fun n hn => (second_intensity_bound n hn).trans_eq (by ring))









theorem clockMoment_tendsto_infinity (a : ℕ → ℂ) (eta : ℝ)
    (ha : Summable (fun n => Complex.normSq (a (n+1)))) :
    Tendsto (clockMoment a eta) atTop (𝓝 (momentInfinity a eta)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_dist_le_of_summable (fun n => 2 * Complex.normSq (a (n+1))) _ (ha.mul_left 2)
  intro n
  rw [dist_comm, Real.dist_eq]
  exact clockMoment_succ_bound a eta n

set_option maxHeartbeats 1600000 in
theorem boostedOverlap_tendsto_infinity (b a : ℕ → ℂ) (eta : ℝ) (m : ℕ)
    (ha : Summable (fun n => Complex.normSq (a (n+1))))
    (hb : Summable (fun n => Complex.normSq (b (n+1)))) :
    Tendsto (boostedOverlap b a eta m) atTop (𝓝 (mixedInfinity b a eta m)) := by
  have hza : Summable (fun n => ‖star (b (n+1)) *
      Complex.exp (Complex.I * (eta : ℂ) * m * ((n+1 : ℕ) : ℂ)) * a (n+1)‖) := by
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => boost_correlation_term_bound b a eta m (n+1)) ((ha.add hb).div_const 2)
  have hA : Tendsto (modeIntensity a) atTop (𝓝 (intensityInfinity a)) := ha.hasSum.tendsto_sum_nat
  have hB : Tendsto (modeIntensity b) atTop (𝓝 (intensityInfinity b)) := hb.hasSum.tendsto_sum_nat
  have hZ : Tendsto (boostCorrelation b a eta m) atTop (𝓝 (correlationInfinity b a eta m)) :=
    (Summable.of_norm hza).hasSum.tendsto_sum_nat
  have hE := Real.continuous_exp.continuousAt.tendsto.comp ((hA.add hB).neg.div_const 2)
  have hC := Complex.continuous_ofReal.continuousAt.tendsto.comp hE
  have hS := Complex.continuous_sinh.continuousAt.tendsto.comp hZ
  unfold mixedInfinity
  apply (hC.mul hS).congr' (Filter.Eventually.of_forall ?_)
  intro N
  rw [boosted_overlap, Arithmetic.modePrefactor_eq_exp]
  rfl


/-- Cutoff-160 premises for the independent Fourier transfer. The two
intensity caps keep the overlap Taylor argument in the unit disk. The
moment and signal bounds are the exact thresholds used in the margin. -/
structure Cutoff160Bounds : Prop where
  firstIntensity : modeIntensity firstDisplacement 160 ≤ 1 / 5
  secondIntensity : modeIntensity secondDisplacement 160 ≤ 1 / 5
  firstMoment : fixedFirstMoment 160 ≤ 80506 / 10^6
  secondMoment : fixedSecondMoment 160 ≤ 135759 / 10^6
  mixedSignal : 121605 / 10^6 ≤ |(fixedMixed 1 160 - fixedMixed 0 160).im|

private lemma vertical_cosh_upper : Real.cosh (1/32) ≤ 1001/1000 := by
  have hp := Interval.expSmall_contains (Interval.point_contains (1/32))
    (n := 18) (by norm_num) (by decide)
  have hn := Interval.expSmall_contains (Interval.point_contains (-1/32))
    (n := 18) (by norm_num) (by decide)
  have h := Interval.mul_contains (Interval.add_contains hp hn) (Interval.point_contains (1/2))
  have hu := Interval.le_upper_of_contains (q := 1001/1000) h (by decide +kernel)
  simpa only [Real.cosh_eq, Rat.cast_div, Rat.cast_mul, Rat.cast_neg, Rat.cast_one,
    Rat.cast_ofNat, Rat.cast_inv, div_eq_mul_inv, one_mul, neg_one_mul] using hu

theorem first_tail_at_160 (K : ℕ) : appendedIntensity firstDisplacement 160 K ≤ 1 / 10^9 :=
  (first_fourier_tail 160 K (by decide)).trans (by norm_num [firstStrength])

theorem second_tail_at_160 (K : ℕ) : appendedIntensity secondDisplacement 160 K ≤ 1 / 10^8 := by
  refine (second_fourier_tail 160 K (by decide)).trans ?_
  calc
    _ ≤ (secondStrength ^ 2 * (32 * (1001/1000 : ℝ)) ^ 16 / 4) / (160 : ℝ) ^ 12 := by
      have hp : (0 : ℝ) ≤ Real.cosh (1/32) := (Real.cosh_pos _).le
      gcongr
      all_goals first | exact vertical_cosh_upper | norm_num
    _ ≤ _ := by norm_num [secondStrength]

/-- At any finite extension, the omitted modes contribute at most the
specified intensity budgets. The overlap uses both budgets. -/
theorem fixed_transfer_bounds (h : Cutoff160Bounds) {N : ℕ} (hN : 160 ≤ N) :
    (∀ m : ℕ, ‖fixedMixed m N - fixedMixed m 160‖ ≤ 4 * (1/10^9 + 1/10^8)) ∧
    |fixedFirstMoment N - fixedFirstMoment 160| ≤ 2 * (1/10^9) ∧
    |fixedSecondMoment N - fixedSecondMoment 160| ≤ 2 * (1/10^8) := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_add_of_le hN
  have hx := first_tail_at_160 K
  have hy := second_tail_at_160 K
  have hz : (modeIntensity firstDisplacement (160+K) + modeIntensity secondDisplacement (160+K))/2 ≤ 1 := by
    rw [modeIntensity_add, modeIntensity_add]
    change (modeIntensity firstDisplacement 160 + appendedIntensity firstDisplacement 160 K +
      (modeIntensity secondDisplacement 160 + appendedIntensity secondDisplacement 160 K))/2 ≤ 1
    linarith only [h.firstIntensity, h.secondIntensity, hx, hy]
  refine ⟨fun m => ?_, ?_, ?_⟩
  · exact (boostedOverlap_fourier_bound secondDisplacement firstDisplacement rapidity m 160 K hz).trans
      (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num))
  · exact (clockMoment_fourier_bound firstDisplacement rapidity 160 K).trans
      (mul_le_mul_of_nonneg_left hx (by norm_num))
  · exact (clockMoment_fourier_bound secondDisplacement rapidity 160 K).trans
      (mul_le_mul_of_nonneg_left hy (by norm_num))

theorem fixed_sqrt_bound_from_cutoff (h : Cutoff160Bounds) {N : ℕ} (hN : 160 ≤ N) :
    Real.sqrt (fixedFirstMoment N * fixedSecondMoment N) ≤ 104550 / 10^6 := by
  obtain ⟨_, hx, hy⟩ := fixed_transfer_bounds h hN
  have h1 : fixedFirstMoment N ≤ 80506 / 10^6 + 2 * (1/10^9) := by
    linarith only [(abs_le.mp hx).2, h.firstMoment]
  have h2 : fixedSecondMoment N ≤ 135759 / 10^6 + 2 * (1/10^8) := by
    linarith only [(abs_le.mp hy).2, h.secondMoment]
  rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 104550 / 10^6)]
  exact (mul_le_mul h1 h2 (clockMoment_nonnegative secondDisplacement rapidity N) (by norm_num)).trans
    (by norm_num)

theorem fixed_signal_bound_from_cutoff (h : Cutoff160Bounds) {N : ℕ} (hN : 160 ≤ N) :
    121605 / 10^6 - 8 * (1/10^9 + 1/10^8) ≤ |(fixedMixed 1 N - fixedMixed 0 N).im| := by
  obtain ⟨hm, _, _⟩ := fixed_transfer_bounds h hN
  let u := fixedMixed 1 160 - fixedMixed 0 160
  let v := fixedMixed 1 N - fixedMixed 0 N
  have hd : ‖v-u‖ ≤ 8 * (1/10^9 + 1/10^8) := by
    dsimp [u, v]
    rw [show fixedMixed 1 N - fixedMixed 0 N - (fixedMixed 1 160 - fixedMixed 0 160) =
      (fixedMixed 1 N - fixedMixed 1 160) - (fixedMixed 0 N - fixedMixed 0 160) by abel]
    linarith only [norm_sub_le (fixedMixed 1 N - fixedMixed 1 160) (fixedMixed 0 N - fixedMixed 0 160),
      hm 1, hm 0]
  have hd' : |u.im-v.im| ≤ 8 * (1/10^9 + 1/10^8) := by
    rw [abs_sub_comm, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans hd
  have htri : |u.im| ≤ |v.im| + |u.im-v.im| := by
    have ha := abs_add_le v.im (u.im-v.im)
    rw [show v.im + (u.im-v.im) = u.im by abel] at ha
    exact ha
  have hBase : 121605 / 10^6 ≤ |u.im| := h.mixedSignal
  change _ ≤ |v.im|
  linarith only [hBase, htri, hd']

/-- Rationally certified leftover margin after the full Fourier extension. -/
theorem fixedMargin_from_cutoff (h : Cutoff160Bounds) {N : ℕ} (hN : 160 ≤ N) :
    266483 / 15625000 ≤ fixedMargin N := by
  unfold fixedMargin
  linarith only [fixed_sqrt_bound_from_cutoff h hN, fixed_signal_bound_from_cutoff h hN]







theorem fixedMixed_tendsto (m : ℕ) : Tendsto (fixedMixed m) atTop (𝓝 (fixedMixedInfinity m)) :=
  boostedOverlap_tendsto_infinity _ _ _ _ first_intensity_summable second_intensity_summable

theorem fixedFirstMoment_tendsto : Tendsto fixedFirstMoment atTop (𝓝 fixedFirstMomentInfinity) :=
  clockMoment_tendsto_infinity _ _ first_intensity_summable

theorem fixedSecondMoment_tendsto : Tendsto fixedSecondMoment atTop (𝓝 fixedSecondMomentInfinity) :=
  clockMoment_tendsto_infinity _ _ second_intensity_summable

theorem fixedMargin_tendsto : Tendsto fixedMargin atTop (𝓝 fixedMarginInfinity) := by
  have hi := Complex.continuous_im.continuousAt.tendsto.comp ((fixedMixed_tendsto 1).sub (fixedMixed_tendsto 0))
  have habs := continuous_abs.continuousAt.tendsto.comp hi
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp (fixedFirstMoment_tendsto.mul fixedSecondMoment_tendsto)
  exact habs.sub hsqrt

theorem fixedMarginInfinity_from_cutoff (h : Cutoff160Bounds) :
    266483 / 15625000 ≤ fixedMarginInfinity := by
  apply ge_of_tendsto fixedMargin_tendsto
  filter_upwards [eventually_ge_atTop 160] with N hN
  exact fixedMargin_from_cutoff h hN



end Solve538Fourier

end
end

section

open BigOperators
noncomputable section
namespace Solve538Fourier
namespace Arithmetic

/-- The additive quantities certified on each disjoint set of modes. -/
structure BlockEnvelope where
  intensityX : Interval
  intensityY : Interval
  weightedX : Interval
  weightedY : Interval
  exponent0 : ComplexInterval
  exponent1 : ComplexInterval

/-- Offsets count preceding modes, so the represented modes are
`offset + 1` through `offset + count`, inclusive. -/
def modeSum {A : Type*} [AddCommMonoid A] (f : ℕ → A) (offset count : ℕ) : A :=
  ∑ i ∈ Finset.range count, f (offset+i+1)

def intensityTerm (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  Complex.normSq (a n)

def weightedTerm (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  intensityTerm a n * clockWeight rapidity n

def fixedExponentTerm (m n : ℕ) : ℂ :=
  star (secondDisplacement n) * Complex.exp (Complex.I * (rapidity : ℂ) * m * n) *
    firstDisplacement n

structure CoversBlock (E : BlockEnvelope) (offset count : ℕ) : Prop where
  intensityX : E.intensityX.Contains (modeSum (intensityTerm firstDisplacement) offset count)
  intensityY : E.intensityY.Contains (modeSum (intensityTerm secondDisplacement) offset count)
  weightedX : E.weightedX.Contains (modeSum (weightedTerm firstDisplacement) offset count)
  weightedY : E.weightedY.Contains (modeSum (weightedTerm secondDisplacement) offset count)
  exponent0 : E.exponent0.Contains (modeSum (fixedExponentTerm 0) offset count)
  exponent1 : E.exponent1.Contains (modeSum (fixedExponentTerm 1) offset count)

def BlockEnvelope.zero : BlockEnvelope :=
  ⟨Interval.point 0, Interval.point 0, Interval.point 0, Interval.point 0,
   ComplexInterval.point 0 0, ComplexInterval.point 0 0⟩

def BlockEnvelope.add (E F : BlockEnvelope) : BlockEnvelope :=
  ⟨E.intensityX.add F.intensityX, E.intensityY.add F.intensityY,
   E.weightedX.add F.weightedX, E.weightedY.add F.weightedY,
   E.exponent0.add F.exponent0, E.exponent1.add F.exponent1⟩



private lemma modeSum_add {A : Type*} [AddCommMonoid A] (f : ℕ → A) (offset left right : ℕ) :
    modeSum f offset (left+right) =
      modeSum f offset left + modeSum f (offset+left) right := by
  rw [modeSum, Finset.sum_range_add, modeSum, modeSum]
  simp only [Nat.add_assoc]

theorem CoversBlock.append {E F : BlockEnvelope} {offset left right : ℕ}
    (hE : CoversBlock E offset left) (hF : CoversBlock F (offset+left) right) :
    CoversBlock (E.add F) offset (left+right) := by
  constructor <;> simp only [BlockEnvelope.add, modeSum_add]
  · exact Interval.add_contains hE.intensityX hF.intensityX
  · exact Interval.add_contains hE.intensityY hF.intensityY
  · exact Interval.add_contains hE.weightedX hF.weightedX
  · exact Interval.add_contains hE.weightedY hF.weightedY
  · exact ComplexInterval.add_contains hE.exponent0 hF.exponent0
  · exact ComplexInterval.add_contains hE.exponent1 hF.exponent1











def signalLowerInterval (E : BlockEnvelope) : Interval :=
  (((overlapInterval E.intensityX E.intensityY E.exponent1).im).sub
    (overlapInterval E.intensityX E.intensityY E.exponent0).im).abs

/-- The closed rational comparisons remaining after folding the verified
blocks. These are checked on the rounded endpoints of the blocks. -/
structure ChecksCutoff (E : BlockEnvelope) : Prop where
  intensityX : E.intensityX.hi ≤ 1 / 5
  intensityY : E.intensityY.hi ≤ 1 / 5
  absX : E.intensityX.absUpper ≤ 1
  absY : E.intensityY.absUpper ≤ 1
  neutralNorm : E.exponent0.re.absUpper + E.exponent0.im.absUpper ≤ 1
  boostedNorm : E.exponent1.re.absUpper + E.exponent1.im.absUpper ≤ 1
  momentX : (momentUpperInterval E.intensityX E.weightedX).hi ≤ 80506 / 10^6
  momentY : (momentUpperInterval E.intensityY E.weightedY).hi ≤ 135759 / 10^6
  signal : 121605 / 10^6 ≤ (signalLowerInterval E).lo

private theorem block_abs_le_one {I : Interval} {x : ℝ} (hx : I.Contains x)
    (h : I.absUpper ≤ 1) : |x| ≤ 1 :=
  (Interval.abs_le_absUpper hx).trans (by exact_mod_cast h)

private theorem block_norm_le_one {I : ComplexInterval} {z : ℂ} (hz : I.Contains z)
    (h : I.re.absUpper + I.im.absUpper ≤ 1) : ‖z‖ ≤ 1 := by
  have hr : ((I.re.absUpper + I.im.absUpper : ℚ) : ℝ) ≤ 1 := by exact_mod_cast h
  rw [Rat.cast_add] at hr
  exact (Complex.norm_le_abs_re_add_abs_im z).trans ((add_le_add
    (Interval.abs_le_absUpper hz.1) (Interval.abs_le_absUpper hz.2)).trans hr)

theorem cutoff_from_envelope {E : BlockEnvelope} (h : CoversBlock E 0 160) (c : ChecksCutoff E) :
    Cutoff160Bounds := by
  have hx : E.intensityX.Contains (modeIntensity firstDisplacement 160) := by
    simpa only [modeSum, intensityTerm, Nat.zero_add, modeIntensity] using h.intensityX
  have hy : E.intensityY.Contains (modeIntensity secondDisplacement 160) := by
    simpa only [modeSum, intensityTerm, Nat.zero_add, modeIntensity] using h.intensityY
  have hWx : E.weightedX.Contains (singleWeighted firstDisplacement) := by
    simpa only [modeSum, weightedTerm, intensityTerm, Nat.zero_add, singleWeighted] using h.weightedX
  have hWy : E.weightedY.Contains (singleWeighted secondDisplacement) := by
    simpa only [modeSum, weightedTerm, intensityTerm, Nat.zero_add, singleWeighted] using h.weightedY
  have hz0 : E.exponent0.Contains (boostCorrelation secondDisplacement firstDisplacement rapidity 0 160) := by
    simpa only [modeSum, fixedExponentTerm, Nat.zero_add, boostCorrelation, modeExponent] using h.exponent0
  have hz1 : E.exponent1.Contains (boostCorrelation secondDisplacement firstDisplacement rapidity 1 160) := by
    simpa only [modeSum, fixedExponentTerm, Nat.zero_add, boostCorrelation, modeExponent] using h.exponent1
  have hxUnit := block_abs_le_one hx c.absX
  have hyUnit := block_abs_le_one hy c.absY
  have hnorm : |-(modeIntensity firstDisplacement 160 + modeIntensity secondDisplacement 160)/2| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith only [abs_add_le (modeIntensity firstDisplacement 160) (modeIntensity secondDisplacement 160),
      hxUnit, hyUnit]
  have overlap0 : (overlapInterval E.intensityX E.intensityY E.exponent0).Contains (fixedMixed 0 160) := by
    rw [fixedMixed, boosted_overlap, modePrefactor_eq_exp]
    exact overlap_contains hx hy hz0 hnorm (block_norm_le_one hz0 c.neutralNorm)
  have overlap1 : (overlapInterval E.intensityX E.intensityY E.exponent1).Contains (fixedMixed 1 160) := by
    rw [fixedMixed, boosted_overlap, modePrefactor_eq_exp]
    exact overlap_contains hx hy hz1 hnorm (block_norm_le_one hz1 c.boostedNorm)
  constructor
  · have hX := Interval.le_upper_of_contains hx c.intensityX
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using hX
  · have hY := Interval.le_upper_of_contains hy c.intensityY
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_pow] using hY
  · refine (clockMoment_single_upper firstDisplacement rapidity 160).trans ?_
    have hX := Interval.le_upper_of_contains (momentUpper_contains hx hWx hxUnit) c.momentX
    simpa only [singleWeighted, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] using hX
  · refine (clockMoment_single_upper secondDisplacement rapidity 160).trans ?_
    have hY := Interval.le_upper_of_contains (momentUpper_contains hy hWy hyUnit) c.momentY
    simpa only [singleWeighted, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] using hY
  · rw [Complex.sub_im]
    have hs := Interval.lower_le_of_contains
      (Interval.abs_contains (Interval.sub_contains overlap1.2 overlap0.2)) c.signal
    simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow] using hs



end Arithmetic
end Solve538Fourier

end
end

section

namespace Solve538Fourier

/-- Endpoints are integer multiples of the comparator's existing rounding
unit. The executable multiplication below never normalizes a rational. -/
structure GridInterval where
  lo : ℤ
  hi : ℤ
  deriving DecidableEq, Repr

namespace GridInterval

def denominator : ℤ := 10 ^ 18

theorem denominator_pos : 0 < denominator := by norm_num [denominator]

def coordinate (a : ℤ) : ℚ := (a : ℚ) / (denominator : ℚ)

def view (I : GridInterval) : Interval := ⟨coordinate I.lo, coordinate I.hi⟩

def upperDiv (a d : ℤ) : ℤ := -((-a) / d)

def mul (I J : GridInterval) : GridInterval :=
  let p := min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi))
  let q := max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))
  ⟨p / denominator, upperDiv q denominator⟩

theorem floor_ratio (p d : ℤ) (hd : 0 < d) : ⌊(p : ℚ) / (d : ℚ)⌋ = p / d := by
  have hD : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  apply Int.floor_eq_iff.mpr
  constructor
  · exact (le_div_iff₀ hD).mpr (by exact_mod_cast Int.ediv_mul_le p hd.ne')
  · apply (div_lt_iff₀ hD).mpr
    have h := (Int.ediv_lt_iff_lt_mul hd).mp (show p / d < p / d + 1 by omega)
    exact_mod_cast h

theorem ceil_ratio (p d : ℤ) (hd : 0 < d) : ⌈(p : ℚ) / (d : ℚ)⌉ = upperDiv p d := by
  rw [upperDiv, ← floor_ratio (-p) d hd, Int.cast_neg, neg_div, Int.floor_neg, neg_neg]

private lemma cast_grid : (denominator : ℚ) = Interval.grid := by
  norm_num [denominator, Interval.grid]

private lemma denominator_rat_pos : (0 : ℚ) < (denominator : ℚ) := by
  exact_mod_cast denominator_pos

private lemma grid_cancel (p : ℤ) :
    ((p : ℚ)/((denominator : ℚ)*(denominator : ℚ))) * (denominator : ℚ) = (p : ℚ)/(denominator : ℚ) := by
  rw [← div_div, div_mul_cancel₀ _ denominator_rat_pos.ne']

private lemma product_coord (a b : ℤ) :
    coordinate a * coordinate b = ((a*b : ℤ) : ℚ)/((denominator : ℚ)*(denominator : ℚ)) := by
  rw [coordinate, coordinate, Int.cast_mul, mul_div_mul_comm]

/-- The integer implementation gives exactly the same rounded interval
as the existing verified rational multiplication. -/
theorem mul_view (I J : GridInterval) : (I.mul J).view = I.view.mul J.view := by
  have hh := mul_nonneg denominator_rat_pos.le denominator_rat_pos.le
  simp only [mul, view, Interval.mul, Interval.out, Interval.roundDown, Interval.roundUp, ← cast_grid]
  simp only [product_coord, min_div_div_right hh, max_div_div_right hh, ← Int.cast_min, ← Int.cast_max,
    grid_cancel, floor_ratio _ _ denominator_pos, ceil_ratio _ _ denominator_pos]
  rfl








end GridInterval
end Solve538Fourier

end

section

namespace Solve538Fourier
namespace GridInterval

def ofRatio (p d : ℤ) : GridInterval :=
  ⟨(p*denominator)/d, upperDiv (p*denominator) d⟩

def add (I J : GridInterval) : GridInterval := ⟨I.lo+J.lo, I.hi+J.hi⟩
def neg (I : GridInterval) : GridInterval := ⟨-I.hi, -I.lo⟩
def sub (I J : GridInterval) : GridInterval := I.add J.neg
def abs (I : GridInterval) : GridInterval := ⟨max 0 (max I.lo (-I.hi)), max |I.lo| |I.hi|⟩

private lemma grid_eq : (denominator : ℚ) = Interval.grid := by
  norm_num [denominator, Interval.grid]

private lemma den_pos : (0 : ℚ) < (denominator : ℚ) := by exact_mod_cast denominator_pos

private lemma coordinate_scaled (a : ℤ) : coordinate a * Interval.grid = a := by
  rw [coordinate, ← grid_eq, div_mul_cancel₀ _ den_pos.ne']

private lemma round_coordinate (a : ℤ) :
    Interval.roundDown (coordinate a) = coordinate a ∧ Interval.roundUp (coordinate a) = coordinate a := by
  constructor
  · rw [Interval.roundDown, coordinate_scaled, Int.floor_intCast, ← grid_eq]
    rfl
  · rw [Interval.roundUp, coordinate_scaled, Int.ceil_intCast, ← grid_eq]
    rfl

theorem ofRatio_view (p d : ℤ) (hd : 0 < d) :
    (ofRatio p d).view = Interval.point ((p : ℚ) / (d : ℚ)) := by
  have he : ((p : ℚ) / (d : ℚ)) * (denominator : ℚ) = ((p * denominator : ℤ) : ℚ) / (d : ℚ) := by
    rw [Int.cast_mul]
    ring
  simp only [ofRatio, view, Interval.point, Interval.out, Interval.roundDown, Interval.roundUp,
    ← grid_eq, coordinate, he, floor_ratio _ _ hd, ceil_ratio _ _ hd]

private lemma coordinate_add (a b : ℤ) : coordinate (a+b) = coordinate a + coordinate b := by
  simp only [coordinate, Int.cast_add, add_div]

private lemma coordinate_neg (a : ℤ) : coordinate (-a) = -(coordinate a) := by
  simp only [coordinate, Int.cast_neg, neg_div]

private lemma coordinate_max (a b : ℤ) : coordinate (max a b) = max (coordinate a) (coordinate b) := by
  simp only [coordinate, Int.cast_max, max_div_div_right den_pos.le]

private lemma coordinate_abs (a : ℤ) : coordinate |a| = |coordinate a| := by
  simp only [coordinate, Int.cast_abs, abs_div, abs_of_pos den_pos]

theorem add_view (I J : GridInterval) : (I.add J).view = I.view.add J.view := by
  simp only [add, view, Interval.add, Interval.out, ← coordinate_add, (round_coordinate _).1,
    (round_coordinate _).2]

theorem neg_view (I : GridInterval) : I.neg.view = I.view.neg := by
  simp only [neg, view, Interval.neg, Interval.out, ← coordinate_neg, (round_coordinate _).1,
    (round_coordinate _).2]

theorem sub_view (I J : GridInterval) : (I.sub J).view = I.view.sub J.view := by
  rw [sub, Interval.sub, add_view, neg_view]

theorem abs_view (I : GridInterval) : I.abs.view = I.view.abs := by
  change {lo := coordinate (max 0 (max I.lo (-I.hi))), hi := coordinate (max |I.lo| |I.hi|)} =
    Interval.out (max 0 (max (coordinate I.lo) (-coordinate I.hi))) (max |coordinate I.lo| |coordinate I.hi|)
  have hz : coordinate 0 = 0 := by simp [coordinate]
  have hL : Interval.roundDown (max 0 (max (coordinate I.lo) (-coordinate I.hi))) =
      coordinate (max 0 (max I.lo (-I.hi))) := by
    rw [← coordinate_neg, ← coordinate_max, ← hz, ← coordinate_max]
    exact (round_coordinate _).1
  have hU : Interval.roundUp (max |coordinate I.lo| |coordinate I.hi|) = coordinate (max |I.lo| |I.hi|) := by
    rw [← coordinate_abs, ← coordinate_abs, ← coordinate_max]
    exact (round_coordinate _).2
  simp only [Interval.out, hL, hU]

def pow (I : GridInterval) : ℕ → GridInterval
  | 0 => ofRatio 1 1
  | n+1 => (pow I n).mul I

theorem pow_view (I : GridInterval) (n : ℕ) : (I.pow n).view = I.view.pow n := by
  induction n with
  | zero => simpa only [pow, Interval.pow, ofRatio_view 1 1 (by decide), Int.cast_one, div_one]
  | succ n ih => simp only [pow, Interval.pow, mul_view, ih]

end GridInterval

structure GridRectangle where
  re : GridInterval
  im : GridInterval
  deriving DecidableEq, Repr

namespace GridRectangle

def view (I : GridRectangle) : ComplexInterval := ⟨I.re.view,I.im.view⟩

def ofRatio (a b c d : ℤ) : GridRectangle :=
  ⟨GridInterval.ofRatio a b, GridInterval.ofRatio c d⟩

def ofReal (I : GridInterval) : GridRectangle := ⟨I, GridInterval.ofRatio 0 1⟩

def add (I J : GridRectangle) : GridRectangle := ⟨I.re.add J.re, I.im.add J.im⟩

def mul (I J : GridRectangle) : GridRectangle :=
  ⟨(I.re.mul J.re).sub (I.im.mul J.im), (I.re.mul J.im).add (I.im.mul J.re)⟩

def normSq (I : GridRectangle) : GridInterval := (I.re.mul I.re).add (I.im.mul I.im)

theorem ofRatio_view (a b c d : ℤ) (hb : 0 < b) (hd : 0 < d) :
    (ofRatio a b c d).view = ComplexInterval.point ((a : ℚ) / (b : ℚ)) ((c : ℚ) / (d : ℚ)) := by
  simp only [ofRatio, view, ComplexInterval.point, GridInterval.ofRatio_view a b hb, GridInterval.ofRatio_view c d hd]

theorem ofReal_view (I : GridInterval) : (ofReal I).view = ComplexInterval.ofReal I.view := by
  simp only [ofReal, view, ComplexInterval.ofReal, GridInterval.ofRatio_view 0 1 (by decide),
    Int.cast_zero, zero_div]

theorem add_view (I J : GridRectangle) : (I.add J).view = I.view.add J.view := by
  simp only [add, view, ComplexInterval.add, GridInterval.add_view]

theorem mul_view (I J : GridRectangle) : (I.mul J).view = I.view.mul J.view := by
  simp only [mul, view, ComplexInterval.mul, GridInterval.mul_view, GridInterval.sub_view, GridInterval.add_view]

theorem normSq_view (I : GridRectangle) : I.normSq.view = I.view.normSq := by
  simp only [normSq, view, ComplexInterval.normSq, GridInterval.mul_view, GridInterval.add_view]

def pow (I : GridRectangle) : ℕ → GridRectangle
  | 0 => ofRatio 1 1 0 1
  | n+1 => (pow I n).mul I

theorem pow_view (I : GridRectangle) (n : ℕ) : (I.pow n).view = I.view.pow n := by
  induction n with
  | zero =>
      simp only [pow, ComplexInterval.pow, ofRatio_view 1 1 0 1 (by decide) (by decide),
        Int.cast_one, Int.cast_zero, div_one]
  | succ n ih => simp only [pow, ComplexInterval.pow, mul_view, ih]

def binaryPower (I : GridRectangle) : ℕ → ℕ → GridRectangle
  | 0, _ => ofRatio 1 1 0 1
  | bits+1, n =>
      let q := binaryPower I bits (n/2)
      let evenPart := q.mul q
      if n%2 = 0 then evenPart else evenPart.mul I

theorem binaryPower_view (I : GridRectangle) (bits n : ℕ) :
    (binaryPower I bits n).view = Arithmetic.binaryPower I.view bits n := by
  induction bits generalizing n with
  | zero =>
      simp only [binaryPower, Arithmetic.binaryPower, ofRatio_view 1 1 0 1 (by decide) (by decide),
        Int.cast_one, Int.cast_zero, div_one]
  | succ bits ih =>
      simp only [binaryPower, Arithmetic.binaryPower]
      split <;> simp only [mul_view, ih]

end GridRectangle
end Solve538Fourier

end

section

open BigOperators
namespace Solve538Fourier.Arithmetic

private def gridSincStep : GridRectangle :=
  ⟨⟨9995117584851 * 10^5, 9995117584852 * 10^5⟩,
   ⟨312449139853 * 10^5, 312449139854 * 10^5⟩⟩

private def gridNeutralStep : GridRectangle :=
  ⟨⟨7692389013639 * 10^5, 7692389013641 * 10^5⟩,
   ⟨-6389612763138 * 10^5, -6389612763135 * 10^5⟩⟩

private def gridClockStep : GridRectangle :=
  ⟨⟨9405421046832 * 10^5, 9405421046833 * 10^5⟩,
   ⟨3396771251026 * 10^5, 3396771251027 * 10^5⟩⟩

private def gridCosh : GridInterval := ⟨10004883209877 * 10^5, 10004883209878 * 10^5⟩
private def gridSinh : GridInterval := ⟨312550865113 * 10^5, 312550865114 * 10^5⟩

private lemma gridSincStep_view : gridSincStep.view = sincStep := by
  norm_num [gridSincStep, sincStep, GridRectangle.view, GridInterval.view, GridInterval.coordinate,
    GridInterval.denominator]
private lemma gridNeutralStep_view : gridNeutralStep.view = neutralStep := by
  norm_num [gridNeutralStep, neutralStep, GridRectangle.view, GridInterval.view, GridInterval.coordinate,
    GridInterval.denominator]
private lemma gridClockStep_view : gridClockStep.view = clockStep := by
  norm_num [gridClockStep, clockStep, GridRectangle.view, GridInterval.view, GridInterval.coordinate,
    GridInterval.denominator]
private lemma gridCosh_view : gridCosh.view = verticalCosh := by
  norm_num [gridCosh, verticalCosh, GridInterval.view, GridInterval.coordinate, GridInterval.denominator]
private lemma gridSinh_view : gridSinh.view = verticalSinh := by
  norm_num [gridSinh, verticalSinh, GridInterval.view, GridInterval.coordinate, GridInterval.denominator]

private def gridSincPhase (n : ℕ) : GridRectangle := GridRectangle.binaryPower gridSincStep 8 n
private def gridNeutralPhase (n : ℕ) : GridRectangle := GridRectangle.binaryPower gridNeutralStep 8 n

private lemma gridSincPhase_view (n : ℕ) : (gridSincPhase n).view = sincPhase n := by
  simp only [gridSincPhase, GridRectangle.binaryPower_view, gridSincStep_view, sincPhase]

private lemma gridNeutralPhase_view (n : ℕ) : (gridNeutralPhase n).view = neutralPhaseInterval n := by
  simp only [gridNeutralPhase, GridRectangle.binaryPower_view, gridNeutralStep_view, neutralPhaseInterval]

private def gridFirstShape (n : ℕ) : GridInterval :=
  ((gridSincPhase n).im.mul (GridInterval.ofRatio 32 n)).pow 8

private lemma gridFirstShape_view (n : ℕ) (hp : 0 < n) :
    (gridFirstShape n).view = firstShapeInterval n := by
  have hn : (0 : ℤ) < n := by exact_mod_cast hp
  have hr : (gridSincPhase n).im.view = (sincPhase n).im := congrArg ComplexInterval.im (gridSincPhase_view n)
  simp only [gridFirstShape, firstShapeInterval, GridInterval.pow_view, GridInterval.mul_view,
    GridInterval.ofRatio_view 32 n hn, Int.cast_ofNat, Int.cast_natCast, hr]

private def gridVerticalSin (n : ℕ) : GridRectangle :=
  ⟨(gridSincPhase n).im.mul gridCosh, ((gridSincPhase n).re.mul gridSinh).neg⟩

private lemma gridVerticalSin_view (n : ℕ) : (gridVerticalSin n).view = verticalSin n := by
  have hr : (gridSincPhase n).re.view = (sincPhase n).re := congrArg ComplexInterval.re (gridSincPhase_view n)
  have hi : (gridSincPhase n).im.view = (sincPhase n).im := congrArg ComplexInterval.im (gridSincPhase_view n)
  simp only [gridVerticalSin, GridRectangle.view, verticalSin, GridInterval.mul_view,
    GridInterval.neg_view, gridCosh_view, gridSinh_view, hi, hr]

private def gridVerticalInverse (n : ℕ) : GridRectangle :=
  GridRectangle.ofRatio (32*n) ((n : ℤ)^2+1) 32 ((n : ℤ)^2+1)

private lemma gridVerticalInverse_view (n : ℕ) :
    (gridVerticalInverse n).view = verticalInverse n := by
  have hp : (0 : ℤ) < (n : ℤ)^2+1 := by positivity
  simp only [gridVerticalInverse, verticalInverse, GridRectangle.ofRatio_view _ _ _ _ hp hp,
    Int.cast_natCast, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_one, Int.cast_ofNat]

private def gridSecondCore (n : ℕ) : GridRectangle :=
  (GridRectangle.ofRatio 1 2 n 2).mul (((gridVerticalSin n).mul (gridVerticalInverse n)).pow 8)

private lemma gridSecondCore_view (n : ℕ) :
    (gridSecondCore n).view = secondCoreInterval n := by
  simp only [gridSecondCore, secondCoreInterval, GridRectangle.mul_view, GridRectangle.pow_view,
    GridRectangle.ofRatio_view 1 2 (n : ℤ) 2 (by decide) (by decide),
    Int.cast_one, Int.cast_ofNat, Int.cast_natCast, gridVerticalSin_view, gridVerticalInverse_view]

private def gridFirstIntensity (n : ℕ) : GridInterval :=
  (GridInterval.ofRatio (9*n) 10000).mul ((gridFirstShape n).pow 2)

private lemma gridFirstIntensity_view (n : ℕ) (hp : 0 < n) :
    (gridFirstIntensity n).view = firstIntensityInterval n := by
  have h : ((↑(9*(n : ℤ)) : ℚ) / ((10000 : ℤ) : ℚ)) = (3/100 : ℚ)^2 * n := by
    push_cast
    ring
  simp only [gridFirstIntensity, firstIntensityInterval, GridInterval.mul_view, GridInterval.pow_view,
    GridInterval.ofRatio_view (9*n) 10000 (by decide), gridFirstShape_view n hp, h]

private def gridSecondIntensity (n : ℕ) : GridInterval :=
  (GridInterval.ofRatio (9*n) 1000000).mul (gridSecondCore n).normSq

private lemma gridSecondIntensity_view (n : ℕ) :
    (gridSecondIntensity n).view = secondIntensityInterval n := by
  have h : ((↑(9*(n : ℤ)) : ℚ) / ((1000000 : ℤ) : ℚ)) = (3/1000 : ℚ)^2 * n := by
    push_cast
    ring
  simp only [gridSecondIntensity, secondIntensityInterval, GridInterval.mul_view, GridRectangle.normSq_view,
    GridInterval.ofRatio_view (9*n) 1000000 (by decide), gridSecondCore_view, h]

private def gridBoostedMode (n : ℕ) : GridRectangle :=
  let c := (GridInterval.ofRatio (9*n) 100000).mul (gridFirstShape n)
  (GridRectangle.ofReal c).mul (gridSecondCore n)

private lemma gridBoostedMode_view (n : ℕ) (hp : 0 < n) :
    (gridBoostedMode n).view = boostedModeInterval n := by
  have h : ((↑(9*(n : ℤ)) : ℚ) / ((100000 : ℤ) : ℚ)) = 3/100 * (3/1000) * (n : ℚ) := by
    push_cast
    ring
  simp only [gridBoostedMode, boostedModeInterval, GridRectangle.mul_view, GridRectangle.ofReal_view,
    GridInterval.mul_view, GridInterval.ofRatio_view (9*n) 100000 (by decide), gridSecondCore_view,
    gridFirstShape_view n hp, h]

private def gridWeight (n : ℕ) : GridInterval :=
  if 16 < n then (GridRectangle.binaryPower gridClockStep 8 n).im.abs.mul (GridInterval.ofRatio 2 1)
  else GridInterval.ofRatio 0 1

private lemma gridWeight_view (n : ℕ) : (gridWeight n).view = clockWeightInterval n := by
  have hi : (GridRectangle.binaryPower gridClockStep 8 n).im.view =
      (binaryPower clockStep 8 n).im := congrArg ComplexInterval.im
        ((GridRectangle.binaryPower_view gridClockStep 8 n).trans (by rw [gridClockStep_view]))
  simp only [gridWeight, clockWeightInterval]
  split
  · simp only [GridInterval.mul_view, GridInterval.abs_view, hi,
      GridInterval.ofRatio_view 2 1 (by decide), Int.cast_ofNat, Int.cast_one, div_one]
  · simp only [GridInterval.ofRatio_view 0 1 (by decide), Int.cast_zero, zero_div]

/-- Closed grid computation of the six additive quantities in a block. -/
structure GridEnvelope where
  intensityX : GridInterval
  intensityY : GridInterval
  weightedX : GridInterval
  weightedY : GridInterval
  exponent0 : GridRectangle
  exponent1 : GridRectangle
  deriving DecidableEq, Repr

namespace GridEnvelope

def view (E : GridEnvelope) : BlockEnvelope :=
  ⟨E.intensityX.view, E.intensityY.view, E.weightedX.view, E.weightedY.view, E.exponent0.view, E.exponent1.view⟩

def zero : GridEnvelope :=
  let q := GridInterval.ofRatio 0 1
  let z := GridRectangle.ofRatio 0 1 0 1
  ⟨q,q,q,q,z,z⟩

def add (E F : GridEnvelope) : GridEnvelope :=
  ⟨E.intensityX.add F.intensityX, E.intensityY.add F.intensityY, E.weightedX.add F.weightedX,
   E.weightedY.add F.weightedY, E.exponent0.add F.exponent0, E.exponent1.add F.exponent1⟩

theorem zero_view : zero.view = BlockEnvelope.zero := by
  simp only [zero, view, BlockEnvelope.zero, GridInterval.ofRatio_view 0 1 (by decide),
    GridRectangle.ofRatio_view 0 1 0 1 (by decide) (by decide), Int.cast_zero, zero_div]

theorem add_view (E F : GridEnvelope) : (E.add F).view = E.view.add F.view := by
  simp only [add, view, BlockEnvelope.add, GridInterval.add_view, GridRectangle.add_view]

end GridEnvelope

def gridRow (n : ℕ) : GridEnvelope :=
  let x := gridFirstIntensity n
  let y := gridSecondIntensity n
  let w := gridWeight n
  let z := gridBoostedMode n
  ⟨x,y,x.mul w,y.mul w,z.mul (gridNeutralPhase n),z⟩

theorem gridRow_covers (i : ℕ) (hi : i < 160) : CoversBlock (gridRow (i+1)).view i 1 := by
  have hp : 0 < i+1 := by omega
  have hn : i+1 ≤ 160 := by omega
  constructor <;> simp only [gridRow, GridEnvelope.view, modeSum, Finset.sum_range_one, Nat.add_zero]
  · rw [gridFirstIntensity_view (i+1) hp]
    exact firstIntensity_contains (i+1) hp hn
  · rw [gridSecondIntensity_view]
    exact secondIntensity_contains (i+1) hn
  · rw [GridInterval.mul_view, gridFirstIntensity_view (i+1) hp, gridWeight_view]
    exact Interval.mul_contains (firstIntensity_contains (i+1) hp hn) (clockWeight_contains (i+1) hn)
  · rw [GridInterval.mul_view, gridSecondIntensity_view, gridWeight_view]
    exact Interval.mul_contains (secondIntensity_contains (i+1) hn) (clockWeight_contains (i+1) hn)
  · rw [GridRectangle.mul_view, gridBoostedMode_view (i+1) hp, gridNeutralPhase_view, fixedExponentTerm,
      mixed_term_exact, show ((↑(0 : ℕ) : ℝ)-1) * rapidity * ↑(i+1) = -(rapidity * ↑(i+1)) by push_cast; ring]
    exact ComplexInterval.mul_contains (boostedMode_contains (i+1) hp hn) (neutralPhase_contains (i+1) hn)
  · rw [gridBoostedMode_view (i+1) hp, fixedExponentTerm, mixed_term_exact]
    simpa using boostedMode_contains (i+1) hp hn

def gridBlock (offset : ℕ) : ℕ → GridEnvelope
  | 0 => GridEnvelope.zero
  | count+1 => (gridBlock offset count).add (gridRow (offset+count+1))

theorem gridBlock_covers (offset count : ℕ) (h : offset+count ≤ 160) :
    CoversBlock (gridBlock offset count).view offset count := by
  induction count with
  | zero =>
      rw [gridBlock, GridEnvelope.zero_view]
      have hr : (Interval.point 0).Contains 0 := by simpa only [Rat.cast_zero] using Interval.point_contains 0
      have hc : (ComplexInterval.point 0 0).Contains 0 := by
        convert ComplexInterval.point_contains 0 0 using 1
        apply Complex.ext <;> norm_num
      constructor <;> first
        | simpa only [BlockEnvelope.zero, modeSum, Finset.range_zero, Finset.sum_empty] using hr
        | simpa only [BlockEnvelope.zero, modeSum, Finset.range_zero, Finset.sum_empty] using hc
  | succ count ih =>
      rw [gridBlock, GridEnvelope.add_view]
      exact (ih (by omega)).append (gridRow_covers (offset+count) (by omega))

end Solve538Fourier.Arithmetic

end

section

namespace Solve538Fourier.Arithmetic

def modeOneGrid : GridEnvelope :=
  ⟨⟨897659222998216,897659223044184⟩, ⟨4500001525636,4500001526113⟩,
   ⟨0,0⟩, ⟨0,0⟩,
   ⟨⟨63271096384038,63271096389034⟩,⟨6019654086945,6019654091941⟩⟩,
   ⟨⟨44824262810751,44824262814279⟩,⟨45058332597490,45058332601024⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem modeOne_computed : gridBlock 0 1 = modeOneGrid := by decide +kernel

theorem modeOne_covers : CoversBlock modeOneGrid.view 0 1 := by
  rw [← modeOne_computed]
  exact gridBlock_covers 0 1 (by decide)

end Solve538Fourier.Arithmetic

end

section

namespace Solve538Fourier.Arithmetic

private def restOfFirstBlock : GridEnvelope :=
  ⟨⟨86639162852866840,86639162858746751⟩, ⟨26555940922517580,26555940924551315⟩,
   ⟨0,0⟩, ⟨0,0⟩,
   ⟨⟨-4884097164734759,-4884097161712931⟩,⟨-8033126678547835,-8033126675770246⟩⟩,
   ⟨⟨2950886514506273,2950886515100953⟩,⟨44808901822709988,44808901825955160⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem restOfFirstBlock_computed : gridBlock 1 15 = restOfFirstBlock := by decide +kernel

def firstBlockGrid : GridEnvelope := modeOneGrid.add restOfFirstBlock

theorem firstBlock_covers : CoversBlock firstBlockGrid.view 0 16 := by
  have h : CoversBlock restOfFirstBlock.view 1 15 := by
    rw [← restOfFirstBlock_computed]
    exact gridBlock_covers 1 15 (by decide)
  rw [firstBlockGrid, GridEnvelope.add_view]
  exact modeOne_covers.append h

end Solve538Fourier.Arithmetic

end

section

namespace Solve538Fourier.Arithmetic

def block02Grid : GridEnvelope :=
  ⟨⟨71872416742681916, 71872416749593726⟩, ⟨96574181172766447, 96574181182784955⟩, ⟨82712160896701030, 82712160906200794⟩, ⟨118823227398942920, 118823227413582149⟩,
   ⟨⟨8314055779821238, 8314055787926293⟩, ⟨6811373862367209, 6811373870881320⟩⟩, ⟨⟨-1630454292955214, -1630454292065833⟩, ⟨81857519242849312, 81857519251010636⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem block02_computed : gridBlock 16 16 = block02Grid := by decide +kernel

theorem block02_covers : CoversBlock block02Grid.view 16 16 := by
  rw [← block02_computed]
  exact gridBlock_covers 16 16 (by decide)

def throughBlock02Grid : GridEnvelope :=
  firstBlockGrid.add block02Grid

theorem throughBlock02_covers : CoversBlock throughBlock02Grid.view 0 32 := by
  rw [throughBlock02Grid, GridEnvelope.add_view]
  exact firstBlock_covers.append block02_covers

end Solve538Fourier.Arithmetic

end

section

namespace Solve538Fourier.Arithmetic

def block03Grid : GridEnvelope :=
  ⟨⟨8837283290620629, 8837283291867879⟩, ⟨30402968724832347, 30402968729362541⟩, ⟨10684218064507180, 10684218066308924⟩, ⟨36576231363123741, 36576231369628569⟩,
   ⟨⟨-3861520771507409, -3861520768760330⟩, ⟨1400975315907168, 1400975318442597⟩⟩, ⟨⟨-1306387802936480, -1306387802624081⟩, ⟨16260706996050587, 16260706998398102⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem block03_computed : gridBlock 32 16 = block03Grid := by decide +kernel

theorem block03_covers : CoversBlock block03Grid.view 32 16 := by
  rw [← block03_computed]
  exact gridBlock_covers 32 16 (by decide)

def throughBlock03Grid : GridEnvelope :=
  throughBlock02Grid.add block03Grid

theorem throughBlock03_covers : CoversBlock throughBlock03Grid.view 0 48 := by
  rw [throughBlock03Grid, GridEnvelope.add_view]
  exact throughBlock02_covers.append block03_covers

end Solve538Fourier.Arithmetic

end

section

namespace Solve538Fourier.Arithmetic

def block04Grid : GridEnvelope :=
  ⟨⟨175620410222650, 175620410260131⟩, ⟨1171591721314455, 1171591721577245⟩, ⟨280585760200094, 280585760271552⟩, ⟨1831832705079693, 1831832705567333⟩,
   ⟨⟨-26846374922009, -26846374799713⟩, ⟨-185293862419205, -185293862284436⟩⟩, ⟨⟨-66136783007843, -66136782990085⟩, ⟨448088550820027, 448088550917571⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem block04_computed : gridBlock 48 16 = block04Grid := by decide +kernel

theorem block04_covers : CoversBlock block04Grid.view 48 16 := by
  rw [← block04_computed]
  exact gridBlock_covers 48 16 (by decide)

def throughBlock04Grid : GridEnvelope :=
  throughBlock03Grid.add block04Grid

theorem throughBlock04_covers : CoversBlock throughBlock04Grid.view 0 64 := by
  rw [throughBlock04Grid, GridEnvelope.add_view]
  exact throughBlock03_covers.append block04_covers

end Solve538Fourier.Arithmetic

end

section

namespace Solve538Fourier.Arithmetic

def block05Grid : GridEnvelope :=
  ⟨⟨299351368480, 299351368600⟩, ⟨3332041013500, 3332041014754⟩, ⟨423940814959, 423940815169⟩, ⟨4747281708818, 4747281710910⟩,
   ⟨⟨608047372204, 608047372707⟩, ⟨51684436271, 51684436710⟩⟩, ⟨⟨-241664308725, -241664308617⟩, ⟨968531817201, 968531817565⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem block05_computed : gridBlock 64 16 = block05Grid := by decide +kernel

theorem block05_covers : CoversBlock block05Grid.view 64 16 := by
  rw [← block05_computed]
  exact gridBlock_covers 64 16 (by decide)

def throughBlock05Grid : GridEnvelope :=
  throughBlock04Grid.add block05Grid

theorem throughBlock05_covers : CoversBlock throughBlock05Grid.view 0 80 := by
  rw [throughBlock05Grid, GridEnvelope.add_view]
  exact throughBlock04_covers.append block05_covers

end Solve538Fourier.Arithmetic

end

section

namespace Solve538Fourier.Arithmetic

def block06Grid : GridEnvelope :=
  ⟨⟨5661505, 5661523⟩, ⟨96567752, 96567768⟩, ⟨2733412, 2733449⟩, ⟨47259162, 47259197⟩,
   ⟨⟨-9629172, -9629124⟩, ⟨17186208, 17186258⟩⟩, ⟨⟨-10353008, -10352992⟩, ⟨20954546, 20954563⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem block06_computed : gridBlock 80 16 = block06Grid := by decide +kernel

theorem block06_covers : CoversBlock block06Grid.view 80 16 := by
  rw [← block06_computed]
  exact gridBlock_covers 80 16 (by decide)

def throughBlock06Grid : GridEnvelope :=
  throughBlock05Grid.add block06Grid

theorem throughBlock06_covers : CoversBlock throughBlock06Grid.view 0 96 := by
  rw [throughBlock06Grid, GridEnvelope.add_view]
  exact throughBlock05_covers.append block06_covers

end Solve538Fourier.Arithmetic

end

section

namespace Solve538Fourier.Arithmetic

def block07Grid : GridEnvelope :=
  ⟨⟨12, 28⟩, ⟨472, 488⟩, ⟨19, 47⟩, ⟨778, 806⟩,
   ⟨⟨16, 52⟩, ⟨-83, -48⟩⟩, ⟨⟨42, 58⟩, ⟨55, 71⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem block07_computed : gridBlock 96 16 = block07Grid := by decide +kernel

theorem block07_covers : CoversBlock block07Grid.view 96 16 := by
  rw [← block07_computed]
  exact gridBlock_covers 96 16 (by decide)

def throughBlock07Grid : GridEnvelope :=
  throughBlock06Grid.add block07Grid

theorem throughBlock07_covers : CoversBlock throughBlock07Grid.view 0 112 := by
  rw [throughBlock07Grid, GridEnvelope.add_view]
  exact throughBlock06_covers.append block07_covers

end Solve538Fourier.Arithmetic

end

section

namespace Solve538Fourier.Arithmetic

def block08Grid : GridEnvelope :=
  ⟨⟨974938, 974956⟩, ⟨39379154, 39379170⟩, ⟨779879, 779919⟩, ⟨31053403, 31053436⟩,
   ⟨⟨448238, 448293⟩, ⟨3260064, 3260117⟩⟩, ⟨⟨1160910, 1160926⟩, ⟨6082207, 6082223⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem block08_computed : gridBlock 112 16 = block08Grid := by decide +kernel

theorem block08_covers : CoversBlock block08Grid.view 112 16 := by
  rw [← block08_computed]
  exact gridBlock_covers 112 16 (by decide)

def throughBlock08Grid : GridEnvelope :=
  throughBlock07Grid.add block08Grid

theorem throughBlock08_covers : CoversBlock throughBlock08Grid.view 0 128 := by
  rw [throughBlock08Grid, GridEnvelope.add_view]
  exact throughBlock07_covers.append block08_covers

end Solve538Fourier.Arithmetic

end

section

namespace Solve538Fourier.Arithmetic

def block09Grid : GridEnvelope :=
  ⟨⟨30508447, 30508469⟩, ⟨1483378099, 1483378115⟩, ⟨41144168, 41144214⟩, ⟨2001382971, 2001383009⟩,
   ⟨⟨-33706095, -33706043⟩, ⟨-16034659, -16034606⟩⟩, ⟨⟨10385553, 10385569⟩, ⟨212263315, 212263331⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem block09_computed : gridBlock 128 16 = block09Grid := by decide +kernel

theorem block09_covers : CoversBlock block09Grid.view 128 16 := by
  rw [← block09_computed]
  exact gridBlock_covers 128 16 (by decide)

def throughBlock09Grid : GridEnvelope :=
  throughBlock08Grid.add block09Grid

theorem throughBlock09_covers : CoversBlock throughBlock09Grid.view 0 144 := by
  rw [throughBlock09Grid, GridEnvelope.add_view]
  exact throughBlock08_covers.append block09_covers

end Solve538Fourier.Arithmetic

end

section

namespace Solve538Fourier.Arithmetic

def block10Grid : GridEnvelope :=
  ⟨⟨30097956, 30097976⟩, ⟨1713417799, 1713417817⟩, ⟨36289773, 36289812⟩, ⟨2083420241, 2083420279⟩,
   ⟨⟨36612085, 36612137⟩, ⟨9156710, 9156766⟩⟩, ⟨⟨-9837355, -9837339⟩, ⟨226690006, 226690022⟩⟩⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem block10_computed : gridBlock 144 16 = block10Grid := by decide +kernel

theorem block10_covers : CoversBlock block10Grid.view 144 16 := by
  rw [← block10_computed]
  exact gridBlock_covers 144 16 (by decide)

def throughBlock10Grid : GridEnvelope :=
  throughBlock09Grid.add block10Grid

theorem throughBlock10_covers : CoversBlock throughBlock10Grid.view 0 160 := by
  rw [throughBlock10Grid, GridEnvelope.add_view]
  exact throughBlock09_covers.append block10_covers

end Solve538Fourier.Arithmetic

end

section

namespace Solve538Fourier.Arithmetic

def cutoff160Grid : GridEnvelope :=
  ⟨⟨168422441938001589, 168422441952124223⟩, ⟨154712517916713241, 154712517933560281⟩, ⟨93677388743170514, 93677388754543880⟩, ⟨157236042911971727, 157236042933605688⟩,
   ⟨⟨-394529393861625, -394529379859625⟩, ⟨-10601207, 3366373⟩⟩, ⟨⟨-7509774535096, -7509772717162⟩, ⟨143421243942834734, 143421243956690268⟩⟩⟩

theorem cutoff160Grid_computed : throughBlock10Grid = cutoff160Grid := by
  decide +kernel

theorem cutoff160Grid_covers : CoversBlock cutoff160Grid.view 0 160 := by
  rw [← cutoff160Grid_computed]
  exact throughBlock10_covers

theorem cutoff160Grid_checks : ChecksCutoff cutoff160Grid.view := by
  constructor <;> decide +kernel

theorem cutoff160_certified : Cutoff160Bounds :=
  cutoff_from_envelope cutoff160Grid_covers cutoff160Grid_checks

end Solve538Fourier.Arithmetic

end

section

open Filter Topology
namespace Solve538Fourier



theorem verified_finite_margin (N : ℕ) (hN : 160 ≤ N) :
    266483 / 15625000 ≤ fixedMargin N :=
  fixedMargin_from_cutoff Arithmetic.cutoff160_certified hN

theorem verified_limit_margin : 266483 / 15625000 ≤ fixedMarginInfinity :=
  fixedMarginInfinity_from_cutoff Arithmetic.cutoff160_certified







end Solve538Fourier

end

theorem solution :
    (∀ N : ℕ, 160 ≤ N →
        (266483 : ℝ) / 15625000 ≤ Solve538Fourier.fixedMargin N) ∧
      (266483 : ℝ) / 15625000 ≤ Solve538Fourier.fixedMarginInfinity :=
  ⟨Solve538Fourier.verified_finite_margin, Solve538Fourier.verified_limit_margin⟩
