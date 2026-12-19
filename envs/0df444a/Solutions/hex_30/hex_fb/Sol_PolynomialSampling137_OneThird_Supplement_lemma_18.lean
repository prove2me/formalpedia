-- Prove2me | solution 1 for PolynomialSampling137.OneThird.Supplement.lemma_18
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T03:35:19.567112+00:00
-- url     : https://prove2.me/submissions/ba1fc598-dea2-495d-b990-719f755752c0

import Definitions.hex_14.hex_a2.Def_PolynomialSampling137_OneThird_Supplement_FlatSources

noncomputable section
open Finset Real
namespace Tilt83

lemma optimize {A V D : ℝ} (hv : 0 ≤ V)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * A ≤ D + t ^ 2 * V) :
    A ≤ 2 * Real.sqrt (V * D) + D := by
  have hd : 0 ≤ D := by simpa using h 0 le_rfl zero_le_one
  have ha : A ≤ D + V := by simpa using h 1 zero_le_one le_rfl
  by_cases small : A ≤ D
  · linarith [Real.sqrt_nonneg (V * D)]
  have hp : 0 < V := by linarith
  let t := (A-D)/(2*V)
  have ht : 0 ≤ t := div_nonneg (by linarith) (by positivity)
  have ht' : t ≤ 1 := (div_le_one (by positivity : 0 < 2 * V)).mpr (by linarith)
  have he : t * (2 * V) = A-D := div_mul_cancel₀ _ (by positivity)
  have bound : t^2 * V ≤ D := by nlinarith [h t ht ht', mul_nonneg ht hd,
      (congrArg (fun x : ℝ => t * x) he)]
  have hs : t * V ≤ Real.sqrt (V * D) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_le_mul_of_nonneg_left bound hv]
  linarith

lemma tilt {r q x : ℝ} (hr : 0 ≤ r) (hq : 0 < q) :
    r * x ≤ r * Real.log (r/q) + q * Real.exp x - r := by
  rcases hr.eq_or_lt with e|h
  · rw [← e]
    simp [mul_nonneg hq.le (Real.exp_pos x).le]
  have hl := Real.log_le_sub_one_of_pos (show 0 < q * Real.exp x / r by positivity)
  rw [Real.log_div (by positivity) h.ne',Real.log_mul hq.ne' (Real.exp_pos _).ne',
    Real.log_exp] at hl
  have hm := mul_le_mul_of_nonneg_right hl h.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ h.ne'] at hm
  rw [Real.log_div h.ne' hq.ne']
  linarith

lemma mgf {ι : Type*} [Fintype ι] (q g : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : ∑ i, q i = 1)
    (hz : ∑ i, q i * g i = 0) (hb : ∀ i, |g i| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∑ i, q i * Real.exp (t * g i) ≤ Real.exp (t^2 * ∑ i, q i * g i ^ 2) := by
  calc
    _ ≤ ∑ i, (q i + t * (q i * g i) + t^2 * (q i * g i ^ 2)) := by
      apply sum_le_sum
      intro i _
      have b : |t * g i| ≤ 1 := by
        rw [abs_mul,abs_of_nonneg ht]
        exact mul_le_one₀ ht' (abs_nonneg _) (hb i)
      have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le b)).2
      linarith [mul_le_mul_of_nonneg_left h (hq i)]
    _ = t^2 * (∑ i, q i * g i ^ 2) + 1 := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,hs,hz]
      ring
    _ ≤ _ := Real.add_one_le_exp _

open PolynomialSampling137.OneThird
lemma normMass {ι : Type*} [Fintype ι] (r : PMF ι) : ∑ x, mass r x = 1 := by
  unfold mass
  have h := r.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun x _ => r.apply_ne_top x),h,ENNReal.toReal_one]

lemma compareLaw {ι : Type*} [Fintype ι] (r : PMF ι) (q S : ι → ℝ)
    (hq : ∀ i, 0 < q i) (hac : ∀ i, q i = 0 → mass r i = 0)
    (t v : ℝ) (hm : ∑ i, q i * Real.exp (t * S i) ≤ Real.exp v) :
    t * expectation r S ≤ (relativeEntropy (mass r) q).toReal + v := by
  have h1 : ∑ i, q i * Real.exp (t * S i - v) ≤ 1 := by
    simp_rw [Real.exp_sub,← mul_div_assoc]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.exp_pos _)).mpr hm
  have ht := sum_le_sum (s := univ) (fun i _ =>
    tilt (r := mass r i) (x := t * S i - v) ENNReal.toReal_nonneg (hq i))
  have h2 : ∑ i, mass r i * Real.log (mass r i / q i) ≤
      (relativeEntropy (mass r) q).toReal := by
    rw [relativeEntropy,if_pos hac]
    rw [ENNReal.toReal_ofReal']
    refine le_trans ?_ (le_max_left _ _)
    apply sum_le_sum
    intro i _
    by_cases hi : mass r i = 0 <;> simp [hi]
  have he (i : ι) : mass r i * (t * S i - v) = t * (mass r i * S i) - mass r i * v := by ring
  simp_rw [he] at ht
  rw [sum_sub_distrib,← mul_sum,← sum_mul,sum_sub_distrib,sum_add_distrib,normMass] at ht
  unfold expectation
  linarith

end Tilt83
open Tilt83 PolynomialSampling137.OneThird Finset

theorem solution {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, Fintype (Ω i)] (M : ∀ i, PMF (Ω i))
    (hpositive : ∀ i x, 0 < mass (M i) x) (g : ∀ i, Ω i → ℝ)
    (hzero : ∀ i, expectation (M i) (g i) = 0)
    (hbounded : ∀ i x, |g i x| ≤ 1) (R : PMF (∀ i, Ω i))
    (hac : ∀ y, productMass M y = 0 → mass R y = 0) :
    expectation R (fun y => ∑ i, g i (y i)) ≤
      2 * Real.sqrt ((∑ i, expectation (M i) (fun x => g i x ^ 2)) *
        (relativeEntropy (mass R) (productMass M)).toReal) +
        (relativeEntropy (mass R) (productMass M)).toReal := by
  classical
  let V := fun i => expectation (M i) (fun x => g i x ^ 2)
  have hp (y : ∀ i, Ω i) : 0 < productMass M y :=
    prod_pos fun i _ => hpositive i (y i)
  apply optimize
  · exact sum_nonneg fun i _ => sum_nonneg fun x _ =>
      mul_nonneg (hpositive i x).le (sq_nonneg _)
  intro t ht hu
  refine compareLaw R (productMass M) (fun y => ∑ i, g i (y i)) hp hac t (t^2 * ∑ i, V i) ?_
  let w := fun (i : Fin n) (x : Ω i) => mass (M i) x * Real.exp (t * g i x)
  calc
    _ = ∏ i, ∑ x, w i x := by
      rw [Fintype.prod_sum w]
      apply sum_congr rfl
      intro y _
      simp only [w,productMass,mul_sum,Real.exp_sum,prod_mul_distrib]
    _ ≤ ∏ i, Real.exp (t^2 * V i) := by
      apply prod_le_prod
      · exact fun i _ => sum_nonneg fun x _ => mul_nonneg (hpositive i x).le (Real.exp_pos _).le
      · intro i _
        exact mgf (mass (M i)) (g i) (fun x => (hpositive i x).le)
          (normMass _) (hzero i) (hbounded i) ht hu
    _ = _ := by rw [← Real.exp_sum,← mul_sum]

end
