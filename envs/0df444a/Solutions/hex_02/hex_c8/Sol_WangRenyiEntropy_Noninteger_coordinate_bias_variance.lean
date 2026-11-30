-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.coordinate_bias_variance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:52:41.456865+00:00
-- url     : https://prove2.me/submissions/729b460d-c280-421d-9ea5-22c07d06f3e2

import Mathlib
import Definitions.hex_53.hex_56.Def_WangRenyiEntropy_Noninteger_Estimator
import Theorems.hex_9f.hex_7e.Thm_WangRenyiEntropy_Noninteger_poisson_inequalities
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat
namespace CBV
open WangRenyiEntropy.Noninteger
lemma falling_natCast (x j : ℕ) : falling (x : ℝ) j = (x.descFactorial j : ℝ) := by
  unfold falling
  rw [← descPochhammer_eval_eq_prod_range, descPochhammer_eval_eq_descFactorial]
lemma falling_nat_nonneg (x j : ℕ) : 0 ≤ falling (x : ℝ) j := by
  rw [falling_natCast]; positivity
lemma falling_nat_le_pow (x j : ℕ) : falling (x : ℝ) j ≤ (x : ℝ) ^ j := by
  rw [falling_natCast]; exact_mod_cast Nat.descFactorial_le_pow x j
lemma falling_nat_eq_zero {x j : ℕ} (h : x < j) : falling (x : ℝ) j = 0 := by
  rw [falling_natCast]; simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
lemma falling_zero_right (x : ℝ) : falling x 0 = 1 := by simp [falling]
lemma falling_smeval (x : ℝ) (k : ℕ) : (descPochhammer ℤ k).smeval x = falling x k := by
  rw [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
    descPochhammer_map, descPochhammer_eval_eq_prod_range]
  rfl
lemma falling_add (a b : ℝ) (s : ℕ) :
    falling (a + b) s = ∑ i ∈ Finset.range (s + 1),
      (s.choose i : ℝ) * (falling a i * falling b (s - i)) := by
  rw [← falling_smeval, Ring.descPochhammer_smeval_add s (Commute.all a b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [falling_smeval]
noncomputable def pw (lam : ℝ≥0) (x : ℕ) : ℝ := exp (-(lam : ℝ)) * (lam : ℝ) ^ x / (x ! : ℝ)
lemma pw_nonneg (lam : ℝ≥0) (x : ℕ) : 0 ≤ pw lam x := by unfold pw; positivity
lemma integral_po (lam : ℝ≥0) (f : ℕ → ℝ) :
    ∫ x, f x ∂(poissonMeasure lam) = ∑' x, pw lam x * f x := by
  rw [integral_poissonMeasure]; rfl
lemma pw_shift (lam : ℝ≥0) (m r : ℕ) :
    pw lam (m + r) * falling ((m + r : ℕ) : ℝ) r = (lam : ℝ) ^ r * pw lam m := by
  unfold pw
  rw [falling_natCast]
  have h1 : ((m + r).descFactorial r : ℝ) * (m ! : ℝ) = ((m + r) ! : ℝ) := by
    have := Nat.factorial_mul_descFactorial (show r ≤ m + r by omega)
    rw [show m + r - r = m by omega] at this
    exact_mod_cast (by rw [mul_comm]; exact this)
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  have hmr : ((m + r) ! : ℝ) ≠ 0 := by positivity
  field_simp
  rw [← h1, pow_add]; ring
lemma tsum_falling_mul (lam : ℝ≥0) (r : ℕ) (g : ℕ → ℝ) :
    ∑' x, pw lam x * (falling (x : ℝ) r * g x) = (lam : ℝ) ^ r * ∑' m, pw lam m * g (m + r) := by
  set F : ℕ → ℝ := fun x => pw lam x * (falling (x : ℝ) r * g x) with hF
  have hshift : ∀ m, F (m + r) = (lam : ℝ) ^ r * (pw lam m * g (m + r)) := by
    intro m; simp only [hF]
    rw [← mul_assoc, pw_shift]; ring
  have hzero : ∀ i ∈ Finset.range r, F i = 0 := by
    intro i hi; simp only [hF]
    rw [falling_nat_eq_zero (Finset.mem_range.mp hi)]; ring
  by_cases hs : Summable F
  · rw [← hs.sum_add_tsum_nat_add r, Finset.sum_eq_zero hzero, zero_add]
    simp_rw [hshift]; rw [tsum_mul_left]
  · have hs' : ¬ Summable (fun m => F (m + r)) := by rwa [summable_nat_add_iff]
    rw [tsum_eq_zero_of_not_summable hs]
    by_cases hl : (lam : ℝ) ^ r = 0
    · simp [hl]
    · have : ¬ Summable (fun m => pw lam m * g (m + r)) := by
        intro h; apply hs'; simp_rw [hshift]; exact h.mul_left _
      rw [tsum_eq_zero_of_not_summable this, mul_zero]
lemma tsum_pw (lam : ℝ≥0) : ∑' m, pw lam m = 1 := (hasSum_one_poissonMeasure lam).tsum_eq
lemma summable_pw (lam : ℝ≥0) : Summable (pw lam) := (hasSum_one_poissonMeasure lam).summable
lemma integral_falling (lam : ℝ≥0) (r : ℕ) :
    ∫ x, falling (x : ℝ) r ∂(poissonMeasure lam) = (lam : ℝ) ^ r := by
  rw [integral_po]
  have := tsum_falling_mul lam r (fun _ => 1)
  simp only [mul_one] at this
  rw [this, tsum_pw, mul_one]
lemma hasSum_pw_pow (lam : ℝ≥0) (t : ℝ) :
    HasSum (fun x => pw lam x * t ^ x) (exp ((t - 1) * lam)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (t * (lam : ℝ))).mul_left (exp (-(lam : ℝ)))
  rw [← exp_eq_exp_ℝ, ← exp_add] at h
  have e1 : (fun x : ℕ => pw lam x * t ^ x) = fun i => rexp (-↑lam) * ((t * ↑lam) ^ i / ↑i !) := by
    funext x; unfold pw; rw [mul_pow]; ring
  rw [e1, show (t - 1) * (lam : ℝ) = -↑lam + t * ↑lam by ring]
  exact h
lemma summable_pw_pow (lam : ℝ≥0) (t : ℝ) : Summable (fun x => pw lam x * t ^ x) :=
  (hasSum_pw_pow lam t).summable
lemma integrable_po_of_le (lam : ℝ≥0) (f : ℕ → ℝ) (C t : ℝ) (h : ∀ x, |f x| ≤ C * t ^ x) :
    Integrable f (poissonMeasure lam) := by
  rw [integrable_poissonMeasure_iff]
  refine Summable.of_nonneg_of_le (fun x => by positivity) (fun x => ?_)
    ((summable_pw_pow lam t).mul_left C)
  have := pw_nonneg lam x
  calc exp (-(lam : ℝ)) * (lam : ℝ) ^ x / (x ! : ℝ) * ‖f x‖ = pw lam x * |f x| := rfl
    _ ≤ pw lam x * (C * t ^ x) := by gcongr; exact h x
    _ = C * (pw lam x * t ^ x) := by ring
lemma one_add_pow_le_exp (x : ℝ) (hx : 0 ≤ x) (q : ℕ) :
    (1 + x) ^ q ≤ (q ! * exp 1) * exp 1 ^ x := by
  have h := Real.pow_div_factorial_le_exp (x := 1 + x) (by linarith) q
  have hq : (0 : ℝ) < q ! := by positivity
  rw [div_le_iff₀ hq] at h
  rw [Real.exp_one_rpow]
  calc (1 + x) ^ q ≤ exp (1 + x) * q ! := h
    _ = (q ! * exp 1) * exp x := by rw [Real.exp_add]; ring
lemma integrable_po_of_poly (lam : ℝ≥0) (f : ℕ → ℝ) (C : ℝ) (q : ℕ)
    (h : ∀ x : ℕ, |f x| ≤ C * (1 + (x : ℝ)) ^ q) : Integrable f (poissonMeasure lam) := by
  refine integrable_po_of_le lam f (|C| * (q ! * exp 1)) (exp 1) (fun x => ?_)
  calc |f x| ≤ C * (1 + (x : ℝ)) ^ q := h x
    _ ≤ |C| * (1 + (x : ℝ)) ^ q := by gcongr; exact le_abs_self C
    _ ≤ |C| * ((q ! * exp 1) * exp 1 ^ (x : ℝ)) := by
        gcongr; exact one_add_pow_le_exp x (by positivity) q
    _ = |C| * (q ! * exp 1) * exp 1 ^ x := by rw [Real.rpow_natCast]; ring
lemma integrable_falling (lam : ℝ≥0) (r : ℕ) :
    Integrable (fun x : ℕ => falling (x : ℝ) r) (poissonMeasure lam) :=
  integrable_po_of_poly lam _ 1 r fun x => by
    rw [abs_of_nonneg (falling_nat_nonneg x r), one_mul]
    exact (falling_nat_le_pow x r).trans (pow_le_pow_left₀ (by positivity) (by linarith) r)
lemma integrable_falling_mul (lam : ℝ≥0) (r s : ℕ) :
    Integrable (fun x : ℕ => falling (x : ℝ) r * falling (x : ℝ) s) (poissonMeasure lam) :=
  integrable_po_of_poly lam _ 1 (r + s) fun x => by
    rw [abs_of_nonneg (mul_nonneg (falling_nat_nonneg x r) (falling_nat_nonneg x s)), one_mul,
      pow_add]
    exact mul_le_mul ((falling_nat_le_pow x r).trans (pow_le_pow_left₀ (by positivity) (by linarith) r))
      ((falling_nat_le_pow x s).trans (pow_le_pow_left₀ (by positivity) (by linarith) s))
      (falling_nat_nonneg x s) (by positivity)
lemma integral_falling_mul (lam : ℝ≥0) (r s : ℕ) :
    ∫ x, falling (x : ℝ) r * falling (x : ℝ) s ∂(poissonMeasure lam) =
      (lam : ℝ) ^ r * ∑ i ∈ Finset.range (s + 1),
        (s.choose i : ℝ) * (falling (r : ℝ) i * (lam : ℝ) ^ (s - i)) := by
  rw [integral_po, tsum_falling_mul]
  congr 1
  have : ∀ m : ℕ, falling ((m + r : ℕ) : ℝ) s = ∑ i ∈ Finset.range (s + 1),
      (s.choose i : ℝ) * (falling (r : ℝ) i * falling (m : ℝ) (s - i)) := by
    intro m; rw [show ((m + r : ℕ) : ℝ) = (r : ℝ) + (m : ℝ) by push_cast; ring, falling_add]
  simp_rw [this]
  rw [← integral_po]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul, integral_falling]
  · intro i _
    exact ((integrable_falling lam (s - i)).const_mul _).const_mul _
lemma integral_falling_mul_sub (lam : ℝ≥0) (hl : 1 ≤ (lam : ℝ)) (r s : ℕ) :
    |(∫ x, falling (x : ℝ) r * falling (x : ℝ) s ∂(poissonMeasure lam)) - (lam : ℝ) ^ (r + s)|
      * lam ≤ (1 + r) ^ s * (lam : ℝ) ^ (r + s) := by
  rw [integral_falling_mul, Finset.sum_range_succ', Nat.choose_zero_right, falling_zero_right]
  simp only [Nat.cast_one, one_mul, Nat.sub_zero]
  rw [mul_add, pow_add, add_sub_cancel_right]
  have hl0 : (0 : ℝ) ≤ lam := by linarith
  have hsum : ∀ i ∈ Finset.range s, 0 ≤ ((s.choose (i + 1) : ℕ) : ℝ) *
      (falling (r : ℝ) (i + 1) * (lam : ℝ) ^ (s - (i + 1))) := fun i _ =>
    mul_nonneg (by positivity) (mul_nonneg (falling_nat_nonneg r _) (by positivity))
  rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg hsum))]
  have key : ∀ i ∈ Finset.range s, ((s.choose (i + 1) : ℕ) : ℝ) *
      (falling (r : ℝ) (i + 1) * (lam : ℝ) ^ (s - (i + 1))) * lam ≤
      ((s.choose (i + 1) : ℕ) : ℝ) * ((r : ℝ) ^ (i + 1) * 1 ^ (s - (i + 1))) * (lam : ℝ) ^ s := by
    intro i hi
    have hi' : i + 1 ≤ s := Finset.mem_range.mp hi
    have hp : (lam : ℝ) ^ (s - (i + 1)) * lam ≤ (lam : ℝ) ^ s := by
      rw [← pow_succ]; exact pow_le_pow_right₀ hl (by omega)
    calc ((s.choose (i + 1) : ℕ) : ℝ) * (falling (r : ℝ) (i + 1) * (lam : ℝ) ^ (s - (i + 1))) * lam
        = ((s.choose (i + 1) : ℕ) : ℝ) * falling (r : ℝ) (i + 1) *
            ((lam : ℝ) ^ (s - (i + 1)) * lam) := by ring
      _ ≤ ((s.choose (i + 1) : ℕ) : ℝ) * (r : ℝ) ^ (i + 1) * (lam : ℝ) ^ s := by
          gcongr
          exact falling_nat_le_pow r _
      _ = _ := by ring
  calc (lam : ℝ) ^ r * (∑ i ∈ Finset.range s, ((s.choose (i + 1) : ℕ) : ℝ) *
        (falling (r : ℝ) (i + 1) * (lam : ℝ) ^ (s - (i + 1)))) * lam
      = (lam : ℝ) ^ r * (∑ i ∈ Finset.range s, ((s.choose (i + 1) : ℕ) : ℝ) *
        (falling (r : ℝ) (i + 1) * (lam : ℝ) ^ (s - (i + 1))) * lam) := by
        rw [mul_assoc, Finset.sum_mul]
    _ ≤ (lam : ℝ) ^ r * (∑ i ∈ Finset.range s, ((s.choose (i + 1) : ℕ) : ℝ) *
        ((r : ℝ) ^ (i + 1) * 1 ^ (s - (i + 1))) * (lam : ℝ) ^ s) := by
        gcongr (lam : ℝ) ^ r * ?_
        exact Finset.sum_le_sum key
    _ ≤ (lam : ℝ) ^ r * ((1 + r) ^ s * (lam : ℝ) ^ s) := by
        gcongr
        rw [← Finset.sum_mul]
        gcongr
        rw [add_comm (1 : ℝ), add_pow]
        rw [Finset.sum_range_succ' _ s]
        have : 0 ≤ (r : ℝ) ^ 0 * 1 ^ (s - 0) * (s.choose 0 : ℝ) := by positivity
        calc ∑ i ∈ Finset.range s, ((s.choose (i + 1) : ℕ) : ℝ) * ((r : ℝ) ^ (i + 1) * 1 ^ (s - (i + 1)))
            = ∑ i ∈ Finset.range s, (r : ℝ) ^ (i + 1) * 1 ^ (s - (i + 1)) * (s.choose (i + 1) : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ _ := le_add_of_nonneg_right this
    _ = (1 + r) ^ s * ((lam : ℝ) ^ r * (lam : ℝ) ^ s) := by ring
lemma integral_pow_t (lam : ℝ≥0) (t : ℝ) :
    ∫ x, t ^ x ∂(poissonMeasure lam) = exp ((t - 1) * lam) := by
  rw [integral_po]; exact (hasSum_pw_pow lam t).tsum_eq
lemma integrable_pow_t (lam : ℝ≥0) (t : ℝ) :
    Integrable (fun x : ℕ => t ^ x) (poissonMeasure lam) :=
  integrable_po_of_le lam _ 1 |t| fun x => by rw [abs_pow, one_mul]
lemma integrable_ind (lam : ℝ≥0) (P : ℕ → Prop) [DecidablePred P] :
    Integrable (fun x : ℕ => if P x then (1 : ℝ) else 0) (poissonMeasure lam) :=
  integrable_po_of_le lam _ 1 1 fun x => by split_ifs <;> simp
lemma tail_upper (lam : ℝ≥0) (t a : ℝ) (ht : 1 ≤ t) :
    ∫ x, (if a ≤ (x : ℝ) then (1 : ℝ) else 0) ∂(poissonMeasure lam) ≤
      exp ((t - 1) * lam) / t ^ a := by
  have hta : 0 < t ^ a := Real.rpow_pos_of_pos (by linarith) a
  rw [← integral_pow_t, ← integral_div]
  refine integral_mono (integrable_ind lam _) ((integrable_pow_t lam t).div_const _) fun x => ?_
  dsimp only
  split_ifs with h
  · rw [le_div_iff₀ hta, one_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht h
  · positivity
lemma tail_lower (lam : ℝ≥0) (t a : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∫ x, (if (x : ℝ) ≤ a then (1 : ℝ) else 0) ∂(poissonMeasure lam) ≤
      exp ((t - 1) * lam) / t ^ a := by
  have hta : 0 < t ^ a := Real.rpow_pos_of_pos ht0 a
  rw [← integral_pow_t, ← integral_div]
  refine integral_mono (integrable_ind lam _) ((integrable_pow_t lam t).div_const _) fun x => ?_
  dsimp only
  split_ifs with h
  · rw [le_div_iff₀ hta, one_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge ht0 ht1 h
  · positivity
lemma one_add_pow_le_falling (x q : ℕ) :
    (1 + (x : ℝ)) ^ q ≤ falling ((x : ℝ) + q) q := by
  unfold falling
  rw [← Finset.card_range q, ← Finset.prod_const]
  rw [Finset.card_range]
  apply Finset.prod_le_prod (fun _ _ => by positivity)
  intro l hl
  have := Finset.mem_range.mp hl
  have : (l : ℝ) + 1 ≤ q := by exact_mod_cast this
  linarith
lemma integral_one_add_pow (lam : ℝ≥0) (q : ℕ) :
    ∫ x, (1 + (x : ℝ)) ^ q ∂(poissonMeasure lam) ≤ (q + (lam : ℝ)) ^ q := by
  have hint : Integrable (fun x : ℕ => falling ((x : ℝ) + q) q) (poissonMeasure lam) := by
    have : (fun x : ℕ => falling ((x : ℝ) + q) q) = fun x : ℕ => ∑ i ∈ Finset.range (q + 1),
        (q.choose i : ℝ) * (falling (q : ℝ) i * falling (x : ℝ) (q - i)) := by
      funext x; rw [add_comm, falling_add]
    rw [this]
    exact integrable_finsetSum _ fun i _ => ((integrable_falling lam _).const_mul _).const_mul _
  calc ∫ x, (1 + (x : ℝ)) ^ q ∂(poissonMeasure lam)
      ≤ ∫ x, falling ((x : ℝ) + q) q ∂(poissonMeasure lam) := by
        refine integral_mono ?_ hint fun x => one_add_pow_le_falling x q
        exact integrable_po_of_poly lam _ 1 q fun x => by
          rw [one_mul, abs_of_nonneg (by positivity)]
    _ = ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * (falling (q : ℝ) i * (lam : ℝ) ^ (q - i)) := by
        simp_rw [add_comm _ (q : ℝ), falling_add]
        rw [integral_finsetSum _ fun i _ => ((integrable_falling lam _).const_mul _).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_const_mul, integral_const_mul, integral_falling]
    _ ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * ((q : ℝ) ^ i * (lam : ℝ) ^ (q - i)) := by
        gcongr with i hi
        exact falling_nat_le_pow q i
    _ = (q + (lam : ℝ)) ^ q := by
        rw [add_pow]; refine Finset.sum_congr rfl fun i _ => by ring
lemma logScale_ge_one {d : ℕ} (hd : 1 ≤ d) : 1 ≤ logScale d := by
  unfold logScale
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have := Real.log_nonneg hd'
  linarith
lemma taylorDegree_ge (α : ℝ) : 4 * α + 3 ≤ (taylorDegree α : ℝ) := by
  unfold taylorDegree; push_cast
  have := Nat.le_ceil (4 * α); linarith
lemma approxDeg_ge_one (d : ℕ) : 1 ≤ approximationDegree d := by
  unfold approximationDegree; exact le_max_right _ _
lemma pow_two_eq_exp (K : ℕ) (b : ℝ) (hb : 0 < b) : b ^ K = exp (K * Real.log b) := by
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos hb]; ring_nf
lemma K_props {d : ℕ} (hd : 1 ≤ d) :
    logScale d ≤ 64 * (approximationDegree d : ℝ) ∧
    (16 : ℝ) ^ approximationDegree d ≤ 16 * exp (logScale d / 8) ∧
    (256 : ℝ) ^ approximationDegree d ≤ 512 * (d : ℝ) ^ (1 / 4 : ℝ) := by
  have hL := logScale_ge_one hd
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlog2 : (0 : ℝ) < Real.log 2 := by linarith
  set x := logScale d / (32 * Real.log 2) with hx
  have hx0 : 0 ≤ x := by positivity
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd4 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hd' (by norm_num)
  have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
  have h256 : (256 : ℝ) = 2 ^ 8 := by norm_num
  unfold approximationDegree
  rcases Nat.eq_zero_or_pos ⌊x⌋₊ with h0 | hpos
  · rw [h0, show max 0 1 = 1 by rfl]
    have hx1 : x < 1 := by
      have := Nat.lt_floor_add_one x; rw [h0] at this; simpa using this
    have : logScale d < 32 * Real.log 2 := by
      rw [hx, div_lt_one (by positivity)] at hx1; exact hx1
    refine ⟨by push_cast; nlinarith, ?_, ?_⟩
    · have := Real.exp_pos (logScale d / 8)
      have : 1 ≤ exp (logScale d / 8) := Real.one_le_exp (by positivity)
      push_cast; nlinarith
    · push_cast; nlinarith
  · rw [max_eq_left hpos]
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    have hfl2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    have hK1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hpos
    have hKL : (⌊x⌋₊ : ℝ) * (32 * Real.log 2) ≤ logScale d := by
      rw [hx, le_div_iff₀ (by positivity)] at hfl; exact hfl
    refine ⟨?_, ?_, ?_⟩
    · have : x ≤ 2 * ⌊x⌋₊ := by linarith
      rw [hx, div_le_iff₀ (by positivity)] at this
      nlinarith
    · rw [h16, ← pow_mul, pow_two_eq_exp _ 2 (by norm_num)]
      have : ((4 * ⌊x⌋₊ : ℕ) : ℝ) * Real.log 2 ≤ logScale d / 8 := by push_cast; nlinarith
      have := Real.exp_le_exp.mpr this
      have : 0 < exp (logScale d / 8) := Real.exp_pos _
      linarith
    · rw [h256, ← pow_mul, pow_two_eq_exp _ 2 (by norm_num)]
      have h1 : ((8 * ⌊x⌋₊ : ℕ) : ℝ) * Real.log 2 ≤ logScale d / 4 := by push_cast; nlinarith
      have h2 : exp (logScale d / 4) = exp (1 / 4) * (d : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
        unfold logScale
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp]; ring_nf
      have h3 : exp (1 / 4 : ℝ) ≤ 2 := by
        have : exp (1 / 4 : ℝ) ≤ exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        rwa [Real.exp_log (by norm_num)] at this
      calc exp (((8 * ⌊x⌋₊ : ℕ) : ℝ) * Real.log 2) ≤ exp (logScale d / 4) := Real.exp_le_exp.mpr h1
        _ = exp (1 / 4) * (d : ℝ) ^ (1 / 4 : ℝ) := h2
        _ ≤ 2 * (d : ℝ) ^ (1 / 4 : ℝ) := by gcongr
        _ ≤ 512 * (d : ℝ) ^ (1 / 4 : ℝ) := by nlinarith
lemma pow_mul_exp_neg_le (x : ℝ) (hx : 0 ≤ x) (J : ℕ) : x ^ J * exp (-x) ≤ J ! := by
  have h := Real.pow_div_factorial_le_exp (x := x) hx J
  have hJ : (0 : ℝ) < J ! := by positivity
  rw [div_le_iff₀ hJ] at h
  have := Real.exp_pos x
  rw [Real.exp_neg]
  rw [mul_inv_le_iff₀ this]; linarith
end CBV
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Nat
namespace CBV
open WangRenyiEntropy.Noninteger
noncomputable def Tfun (α : ℝ) (d : ℕ) (Q : Polynomial ℝ) (x : ℕ) : ℝ :=
  (40 * logScale d) ^ α * ∑ j ∈ Finset.range (approximationDegree d + 1),
    Q.coeff j * falling (x : ℝ) j / (40 * logScale d) ^ j
noncomputable def Sfun (α : ℝ) (d : ℕ) (Q : Polynomial ℝ) (x : ℕ) : ℝ :=
  if (x : ℝ) ≤ 80 * logScale d then Tfun α d Q x else 0
lemma smallEstimate_eq (α n : ℝ) (hn : 0 < n) (d : ℕ) (hd : 1 ≤ d) (Q : Polynomial ℝ) (x : ℕ) :
    smallEstimate α n d Q x = n ^ (-α) * Sfun α d Q x := by
  have hL := logScale_ge_one hd
  unfold smallEstimate Sfun Tfun
  split_ifs
  · rw [Real.rpow_eq_pow, Real.div_rpow (by positivity) hn.le, Real.rpow_neg hn.le]; ring
  · ring
lemma coeff_sum_bound {α c : ℝ} (hc : ApproximationConstant α c) (d : ℕ) (Q : Polynomial ℝ)
    (hQ : IsBestApproximation α (approximationDegree d) Q) :
    ∑ j ∈ Finset.range (approximationDegree d + 1), |Q.coeff j| ≤ c * 8 ^ approximationDegree d :=
  (hc.2 _ (approxDeg_ge_one d) Q hQ).2
lemma approx_pointwise {α c : ℝ} (hα : 0 < α) (hc : ApproximationConstant α c) (d : ℕ)
    (Q : Polynomial ℝ) (hQ : IsBestApproximation α (approximationDegree d) Q)
    (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |Q.eval u - u ^ α| ≤ c * (approximationDegree d : ℝ) ^ (-2 * α) := by
  have h1 := (hc.2 _ (approxDeg_ge_one d) Q hQ).1
  refine le_trans ?_ h1
  unfold approximationError
  apply le_csSup
  · have hcont : ContinuousOn (fun x : ℝ => |Q.eval x - Real.rpow x α|) (Set.Icc 0 1) := by
      apply Continuous.continuousOn
      exact (Q.continuous.sub (by simpa using Real.continuous_rpow_const hα.le)).abs
    obtain ⟨B, hB⟩ := (isCompact_Icc.bddAbove_image hcont)
    refine ⟨B, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact hB ⟨x, hx, rfl⟩
  · exact ⟨u, hu, rfl⟩
lemma Tfun_eq_sum (α : ℝ) (d : ℕ) (Q : Polynomial ℝ) :
    Tfun α d Q = fun x : ℕ => ∑ j ∈ Finset.range (approximationDegree d + 1),
      ((40 * logScale d) ^ α * Q.coeff j / (40 * logScale d) ^ j) * falling (x : ℝ) j := by
  funext x; unfold Tfun; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring
lemma integrable_Tfun (lam : ℝ≥0) (α : ℝ) (d : ℕ) (Q : Polynomial ℝ) :
    Integrable (Tfun α d Q) (poissonMeasure lam) := by
  rw [Tfun_eq_sum]
  exact integrable_finsetSum _ fun j _ => (integrable_falling lam j).const_mul _
lemma integral_Tfun (lam : ℝ≥0) (α : ℝ) {d : ℕ} (hd : 1 ≤ d) (Q : Polynomial ℝ)
    (hQ : Q.natDegree ≤ approximationDegree d) :
    ∫ x, Tfun α d Q x ∂(poissonMeasure lam) =
      (40 * logScale d) ^ α * Q.eval ((lam : ℝ) / (40 * logScale d)) := by
  have hL := logScale_ge_one hd
  rw [Tfun_eq_sum, integral_finsetSum _ fun j _ => (integrable_falling lam j).const_mul _]
  simp_rw [integral_const_mul, integral_falling]
  rw [Polynomial.eval_eq_sum_range' (n := approximationDegree d + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_pow]; field_simp
lemma Sfun_bound {α c : ℝ} (hc : ApproximationConstant α c) {d : ℕ} (hd : 1 ≤ d)
    (Q : Polynomial ℝ) (hQ : IsBestApproximation α (approximationDegree d) Q) (x : ℕ) :
    |Sfun α d Q x| ≤ c * (40 * logScale d) ^ α * 16 ^ approximationDegree d := by
  have hL := logScale_ge_one hd
  have hcs := coeff_sum_bound hc d Q hQ
  have hc1 : 1 ≤ c := hc.1
  have h40 : 0 < (40 * logScale d) ^ α := Real.rpow_pos_of_pos (by positivity) α
  unfold Sfun
  split_ifs with hx
  · unfold Tfun
    rw [abs_mul, abs_of_pos h40]
    rw [mul_comm c, mul_assoc]
    gcongr
    calc |∑ j ∈ Finset.range (approximationDegree d + 1), Q.coeff j * falling (x : ℝ) j /
          (40 * logScale d) ^ j|
        ≤ ∑ j ∈ Finset.range (approximationDegree d + 1), |Q.coeff j| * 2 ^ approximationDegree d := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
          have hj : j ≤ approximationDegree d := by have := Finset.mem_range.mp hj; omega
          rw [abs_div, abs_mul, abs_of_nonneg (falling_nat_nonneg x j),
            abs_of_pos (by positivity : (0 : ℝ) < (40 * logScale d) ^ j), mul_div_assoc]
          gcongr
          rw [div_le_iff₀ (by positivity)]
          calc falling (x : ℝ) j ≤ (x : ℝ) ^ j := falling_nat_le_pow x j
            _ ≤ (80 * logScale d) ^ j := by gcongr
            _ = 2 ^ j * (40 * logScale d) ^ j := by rw [← mul_pow]; ring_nf
            _ ≤ 2 ^ approximationDegree d * (40 * logScale d) ^ j := by
                gcongr; norm_num
      _ = (∑ j ∈ Finset.range (approximationDegree d + 1), |Q.coeff j|) * 2 ^ approximationDegree d := by
          rw [Finset.sum_mul]
      _ ≤ (c * 8 ^ approximationDegree d) * 2 ^ approximationDegree d := by gcongr
      _ = c * 16 ^ approximationDegree d := by
          rw [show (16 : ℝ) = 8 * 2 by norm_num, mul_pow]; ring
  · rw [abs_zero]; positivity
lemma integrable_Sfun (lam : ℝ≥0) {α c : ℝ} (hc : ApproximationConstant α c) {d : ℕ} (hd : 1 ≤ d)
    (Q : Polynomial ℝ) (hQ : IsBestApproximation α (approximationDegree d) Q) :
    Integrable (Sfun α d Q) (poissonMeasure lam) :=
  integrable_po_of_le lam _ _ 1 fun x => by rw [one_pow, mul_one]; exact Sfun_bound hc hd Q hQ x
lemma integral_falling_ind (lam : ℝ≥0) (j : ℕ) (a : ℝ) :
    ∫ x, falling (x : ℝ) j * (if a < (x : ℝ) then (1 : ℝ) else 0) ∂(poissonMeasure lam) ≤
      (lam : ℝ) ^ j * (exp (lam : ℝ) * 2 ^ j / 2 ^ a) := by
  rw [integral_po, tsum_falling_mul, ← integral_po]
  gcongr
  calc ∫ m, (if a < ((m + j : ℕ) : ℝ) then (1 : ℝ) else 0) ∂(poissonMeasure lam)
      ≤ ∫ m, (if a - j ≤ (m : ℝ) then (1 : ℝ) else 0) ∂(poissonMeasure lam) := by
        refine integral_mono (integrable_ind lam _) (integrable_ind lam _) fun m => ?_
        dsimp only
        split_ifs with h1 h2 <;> try norm_num
        push_cast at h1; exact absurd (by linarith) h2
    _ ≤ exp ((2 - 1) * lam) / 2 ^ (a - j) := tail_upper lam 2 (a - j) (by norm_num)
    _ = exp (lam : ℝ) * 2 ^ j / 2 ^ a := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_natCast]; field_simp; ring_nf
lemma tail_T {α c : ℝ} (hc : ApproximationConstant α c) {d : ℕ} (hd : 1 ≤ d)
    (Q : Polynomial ℝ) (hQ : IsBestApproximation α (approximationDegree d) Q)
    (lam : ℝ≥0) (hlam : (lam : ℝ) ≤ 20 * logScale d) :
    |∫ x, (Tfun α d Q x - Sfun α d Q x) ∂(poissonMeasure lam)| ≤
      (40 * logScale d) ^ α * (c * 8 ^ approximationDegree d) * exp (-(20 * logScale d)) := by
  have hL := logScale_ge_one hd
  set L := logScale d with hLdef
  have hl0 : (0 : ℝ) ≤ lam := lam.2
  have h40 : 0 < (40 * L) ^ α := Real.rpow_pos_of_pos (by positivity) α
  have hfun : (fun x : ℕ => Tfun α d Q x - Sfun α d Q x) = fun x : ℕ =>
      ∑ j ∈ Finset.range (approximationDegree d + 1),
        ((40 * L) ^ α * Q.coeff j / (40 * L) ^ j) *
          (falling (x : ℝ) j * (if 80 * L < (x : ℝ) then (1 : ℝ) else 0)) := by
    funext x
    unfold Sfun
    rw [Tfun_eq_sum]
    simp only [← hLdef]
    by_cases h : (x : ℝ) ≤ 80 * L
    · simp [h, not_lt.mpr h]
    · simp [h, not_le.mp h]
  have hint : ∀ j, Integrable (fun x : ℕ => falling (x : ℝ) j *
      (if 80 * L < (x : ℝ) then (1 : ℝ) else 0)) (poissonMeasure lam) := fun j =>
    integrable_po_of_poly lam _ 1 j fun x => by
      rw [one_mul, abs_mul, abs_of_nonneg (falling_nat_nonneg x j)]
      calc falling (x : ℝ) j * |if 80 * L < (x : ℝ) then (1 : ℝ) else 0| ≤ falling (x : ℝ) j * 1 := by
            gcongr
            · exact falling_nat_nonneg x j
            · split_ifs <;> norm_num
        _ ≤ (1 + (x : ℝ)) ^ j := by
            rw [mul_one]; exact (falling_nat_le_pow x j).trans (pow_le_pow_left₀ (by positivity) (by linarith) j)
  rw [hfun, integral_finsetSum _ fun j _ => (hint j).const_mul _]
  simp_rw [integral_const_mul]
  have hI0 : ∀ j, 0 ≤ ∫ x, falling (x : ℝ) j * (if 80 * L < (x : ℝ) then (1 : ℝ) else 0) ∂(poissonMeasure lam) :=
    fun j => integral_nonneg fun x => mul_nonneg (falling_nat_nonneg x j) (by split_ifs <;> norm_num)
  have h2L : exp (lam : ℝ) / 2 ^ (80 * L) ≤ exp (-(20 * L)) := by
    rw [div_le_iff₀ (by positivity), Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := Real.log_two_gt_d9
    nlinarith
  calc |∑ j ∈ Finset.range (approximationDegree d + 1), (40 * L) ^ α * Q.coeff j / (40 * L) ^ j *
        ∫ x, falling (x : ℝ) j * (if 80 * L < (x : ℝ) then (1 : ℝ) else 0) ∂(poissonMeasure lam)|
      ≤ ∑ j ∈ Finset.range (approximationDegree d + 1),
          (40 * L) ^ α * (|Q.coeff j| * exp (-(20 * L))) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_of_nonneg (hI0 j), abs_div, abs_mul, abs_of_pos h40,
          abs_of_pos (by positivity : (0 : ℝ) < (40 * L) ^ j)]
        have hb := integral_falling_ind lam j (80 * L)
        calc (40 * L) ^ α * |Q.coeff j| / (40 * L) ^ j *
              ∫ x, falling (x : ℝ) j * (if 80 * L < (x : ℝ) then (1 : ℝ) else 0) ∂(poissonMeasure lam)
            ≤ (40 * L) ^ α * |Q.coeff j| / (40 * L) ^ j *
              ((lam : ℝ) ^ j * (exp (lam : ℝ) * 2 ^ j / 2 ^ (80 * L))) := by gcongr
          _ = (40 * L) ^ α * |Q.coeff j| * ((lam : ℝ) * 2 / (40 * L)) ^ j *
              (exp (lam : ℝ) / 2 ^ (80 * L)) := by
              rw [div_pow, mul_pow]; field_simp; ring
          _ ≤ (40 * L) ^ α * |Q.coeff j| * 1 * exp (-(20 * L)) := by
              gcongr
              · apply pow_le_one₀ (by positivity)
                rw [div_le_one (by positivity)]; linarith
          _ = (40 * L) ^ α * (|Q.coeff j| * exp (-(20 * L))) := by ring
    _ = (40 * L) ^ α * (∑ j ∈ Finset.range (approximationDegree d + 1), |Q.coeff j|) *
          exp (-(20 * L)) := by rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
    _ ≤ (40 * L) ^ α * (c * 8 ^ approximationDegree d) * exp (-(20 * L)) := by
        gcongr; exact coeff_sum_bound hc d Q hQ
lemma rpow_le_pow_of_le {b a : ℝ} {J : ℕ} (hb : 1 ≤ b) (ha : a ≤ J) : b ^ a ≤ b ^ J := by
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hb ha
lemma fact_le (J : ℕ) : ((J ! : ℕ) : ℝ) ≤ (J : ℝ) ^ J := by exact_mod_cast Nat.factorial_le_pow J
lemma alpha_le_J {α : ℝ} (hα : 0 < α) : 2 * α ≤ taylorDegree α ∧ α ≤ taylorDegree α ∧
    (4 : ℝ) ≤ taylorDegree α := by
  have := taylorDegree_ge α
  have h3 : (3 : ℝ) < taylorDegree α := by linarith
  have h4 : 4 ≤ taylorDegree α := by exact_mod_cast h3
  refine ⟨by linarith, by linarith, by exact_mod_cast h4⟩
lemma const_A (T : ℝ) (J : ℕ) (hJ : 4 ≤ J) (hJT : 256 * (J : ℝ) ≤ T) :
    (40 : ℝ) ^ J * 4096 ^ J + 16 * 40 ^ J * (J ! : ℝ) ≤ T ^ (3 * J) := by
  have hJ1 : (4 : ℝ) ≤ J := by exact_mod_cast hJ
  have hT1 : 1024 ≤ T := by linarith
  have hf := fact_le J
  have h1 : (40 : ℝ) ^ J * 4096 ^ J ≤ T ^ J * T ^ J := by
    rw [← mul_pow, ← mul_pow]; apply pow_le_pow_left₀ (by norm_num); nlinarith
  have h2 : (40 : ℝ) ^ J * (J ! : ℝ) ≤ T ^ J := by
    calc (40 : ℝ) ^ J * (J ! : ℝ) ≤ 40 ^ J * (J : ℝ) ^ J := by gcongr
      _ = (40 * J) ^ J := by rw [mul_pow]
      _ ≤ T ^ J := by gcongr; nlinarith
  have h3 : (16 : ℝ) ≤ T ^ J := le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))
  have hTJ : (0 : ℝ) ≤ T ^ J := by positivity
  have e : T ^ (3 * J) = T ^ J * T ^ J * T ^ J := by ring
  rw [e]; nlinarith
lemma const_B (c T : ℝ) (J : ℕ) (hc : 1 ≤ c) (hJ : 4 ≤ J) (hJT : 256 * (J : ℝ) ≤ T) :
    c * (16 * 40 ^ J * (J ! : ℝ)) + 8 ^ J * (J ! : ℝ) ≤ c * T ^ (3 * J) := by
  have hJ1 : (4 : ℝ) ≤ J := by exact_mod_cast hJ
  have hT1 : 256 ≤ T := by linarith
  have hf := fact_le J
  have h2 : (40 : ℝ) ^ J * (J ! : ℝ) ≤ T ^ J := by
    calc (40 : ℝ) ^ J * (J ! : ℝ) ≤ 40 ^ J * (J : ℝ) ^ J := by gcongr
      _ = (40 * J) ^ J := by rw [mul_pow]
      _ ≤ T ^ J := by gcongr; nlinarith
  have h8 : (8 : ℝ) ^ J * (J ! : ℝ) ≤ T ^ J := by
    calc (8 : ℝ) ^ J * (J ! : ℝ) ≤ 8 ^ J * (J : ℝ) ^ J := by gcongr
      _ = (8 * J) ^ J := by rw [mul_pow]
      _ ≤ T ^ J := by gcongr; nlinarith
  have h3 : (256 : ℝ) ≤ T ^ J := le_trans hT1 (le_self_pow₀ (by linarith) (by omega))
  have hTJ : (0 : ℝ) ≤ T ^ J := by positivity
  have e : T ^ (3 * J) = T ^ J * T ^ J * T ^ J := by ring
  have h4 : 17 * T ^ J ≤ T ^ (3 * J) := by rw [e]; nlinarith
  have h5 : c * (16 * 40 ^ J * (J ! : ℝ)) ≤ c * (16 * T ^ J) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  nlinarith
noncomputable def ind1 (d : ℕ) (y : ℕ) : ℝ := if (y : ℝ) ≤ 10 * logScale d then 1 else 0
lemma P1_nonneg (lam : ℝ≥0) (d : ℕ) : 0 ≤ ∫ y, ind1 d y ∂(poissonMeasure lam) :=
  integral_nonneg fun y => by unfold ind1; split_ifs <;> norm_num
lemma P1_le_one (lam : ℝ≥0) (d : ℕ) : ∫ y, ind1 d y ∂(poissonMeasure lam) ≤ 1 := by
  calc ∫ y, ind1 d y ∂(poissonMeasure lam) ≤ ∫ _y, (1 : ℝ) ∂(poissonMeasure lam) :=
        integral_mono (integrable_ind lam _) (integrable_const _) fun y => by
          unfold ind1; split_ifs <;> norm_num
    _ = 1 := by simp
lemma P1_small (lam : ℝ≥0) {d : ℕ} (hd : 1 ≤ d) (hlam : 20 * logScale d < lam) :
    ∫ y, ind1 d y ∂(poissonMeasure lam) ≤ exp (-(lam : ℝ) / 8) := by
  have hL := logScale_ge_one hd
  have h := tail_lower lam (1 / 2) (10 * logScale d) (by norm_num) (by norm_num)
  refine le_trans h ?_
  rw [div_le_iff₀ (by positivity), Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := Real.log_two_lt_d9
  rw [one_div, Real.log_inv]
  nlinarith
theorem small_bias {α c : ℝ} (hα : NonintegerOrder α) (hc : ApproximationConstant α c)
    {d : ℕ} (hd : 1 ≤ d) (Q : Polynomial ℝ) (hQ : IsBestApproximation α (approximationDegree d) Q)
    (lam : ℝ≥0) :
    |(∫ y, ind1 d y ∂(poissonMeasure lam)) * ((∫ x, Sfun α d Q x ∂(poissonMeasure lam)) -
        (lam : ℝ) ^ α)| * (logScale d) ^ α ≤ c * (256 * (taylorDegree α : ℝ)) ^ (3 * taylorDegree α) := by
  have hα0 := hα.1
  obtain ⟨h2a, ha, hJ4⟩ := alpha_le_J hα0
  set J := taylorDegree α with hJdef
  have hL := logScale_ge_one hd
  set L := logScale d with hLdef
  set K := approximationDegree d with hKdef
  obtain ⟨hLK, h16K, -⟩ := K_props hd
  rw [← hLdef, ← hKdef] at hLK h16K
  have hc1 : 1 ≤ c := hc.1
  have hl0 : (0 : ℝ) ≤ lam := lam.2
  set T := 256 * (J : ℝ) with hT
  have hT1 : 1024 ≤ T := by rw [hT]; linarith
  have hP0 := P1_nonneg lam d
  have hP1 := P1_le_one lam d
  set P := ∫ y, ind1 d y ∂(poissonMeasure lam) with hP
  have hLa : 0 < L ^ α := Real.rpow_pos_of_pos (by linarith) α
  have h40L : (40 * L) ^ α = 40 ^ α * L ^ α := Real.mul_rpow (by norm_num) (by linarith)
  have hL2a : L ^ α * L ^ α ≤ (L : ℝ) ^ J := by
    rw [← Real.rpow_add (by linarith)]; exact rpow_le_pow_of_le hL (by linarith)
  have h40J : (40 : ℝ) ^ α ≤ 40 ^ J := rpow_le_pow_of_le (by norm_num) ha
  have hJfact := fact_le J
  have hLJe : (L : ℝ) ^ J * exp (-L) ≤ J ! := pow_mul_exp_neg_le L (by linarith) J
  have hTJ : (40 : ℝ) ^ J * (J : ℝ) ^ J ≤ T ^ J := by
    rw [← mul_pow]; gcongr; rw [hT]; nlinarith
  have hTJ1 : (1 : ℝ) ≤ T ^ J := one_le_pow₀ (by linarith)
  have hT3 : T ^ (3 * J) = T ^ J * T ^ J * T ^ J := by ring
  have hSb := Sfun_bound hc hd Q hQ
  by_cases hcase : (lam : ℝ) ≤ 20 * L
  · 
    have hu : (lam : ℝ) / (40 * L) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; linarith
    have happ := approx_pointwise hα0 hc d Q hQ _ hu
    have hET := integral_Tfun lam α hd Q hQ.1
    have htail := tail_T hc hd Q hQ lam hcase
    have hlam_eq : (lam : ℝ) ^ α = (40 * L) ^ α * ((lam : ℝ) / (40 * L)) ^ α := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp
    have hsplit : (∫ x, Sfun α d Q x ∂(poissonMeasure lam)) - (lam : ℝ) ^ α =
        (40 * L) ^ α * (Q.eval ((lam : ℝ) / (40 * L)) - ((lam : ℝ) / (40 * L)) ^ α) -
          ∫ x, (Tfun α d Q x - Sfun α d Q x) ∂(poissonMeasure lam) := by
      rw [integral_sub (integrable_Tfun lam α d Q) (integrable_Sfun lam hc hd Q hQ), hET, hlam_eq]
      ring
    have hKpos : (0 : ℝ) < K := by exact_mod_cast approxDeg_ge_one d
    have hKa : (K : ℝ) ^ (-2 * α) ≤ (L / 64) ^ (-2 * α) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hL64 : (L / 64) ^ (-2 * α) * (L ^ α * L ^ α) = 64 ^ (2 * α) := by
      rw [← Real.rpow_add (by linarith), Real.div_rpow (by linarith) (by norm_num),
        show -2 * α = -(2 * α) by ring, Real.rpow_neg (by linarith), Real.rpow_neg (by norm_num)]
      rw [show α + α = 2 * α by ring]
      field_simp
    have h64 : (64 : ℝ) ^ (2 * α) ≤ 4096 ^ J := by
      rw [show (4096 : ℝ) = 64 ^ 2 by norm_num, ← pow_mul, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num); push_cast; linarith
    have hX1 : (40 * L) ^ α * (c * (K : ℝ) ^ (-2 * α)) * L ^ α ≤ c * (40 ^ J * 4096 ^ J) := by
      rw [h40L]
      calc 40 ^ α * L ^ α * (c * (K : ℝ) ^ (-2 * α)) * L ^ α
          = c * 40 ^ α * ((K : ℝ) ^ (-2 * α) * (L ^ α * L ^ α)) := by ring
        _ ≤ c * 40 ^ α * ((L / 64) ^ (-2 * α) * (L ^ α * L ^ α)) := by gcongr
        _ = c * 40 ^ α * 64 ^ (2 * α) := by rw [hL64]
        _ ≤ c * 40 ^ J * 4096 ^ J := by gcongr
        _ = c * (40 ^ J * 4096 ^ J) := by ring
    have h8K : (8 : ℝ) ^ K ≤ 16 * exp (L / 8) :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num) K) h16K
    have hX2 : (40 * L) ^ α * (c * 8 ^ K) * exp (-(20 * L)) * L ^ α ≤ c * (16 * 40 ^ J * J !) := by
      rw [h40L]
      have he : exp (L / 8) * exp (-(20 * L)) ≤ exp (-L) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
      calc 40 ^ α * L ^ α * (c * 8 ^ K) * exp (-(20 * L)) * L ^ α
          = c * 40 ^ α * (L ^ α * L ^ α) * (8 ^ K * exp (-(20 * L))) := by ring
        _ ≤ c * 40 ^ J * (L : ℝ) ^ J * (16 * exp (L / 8) * exp (-(20 * L))) := by gcongr
        _ = c * 40 ^ J * 16 * ((L : ℝ) ^ J * (exp (L / 8) * exp (-(20 * L)))) := by ring
        _ ≤ c * 40 ^ J * 16 * ((L : ℝ) ^ J * exp (-L)) := by gcongr
        _ ≤ c * 40 ^ J * 16 * J ! := by gcongr
        _ = c * (16 * 40 ^ J * J !) := by ring
    calc |P * ((∫ x, Sfun α d Q x ∂(poissonMeasure lam)) - (lam : ℝ) ^ α)| * L ^ α
        ≤ |(∫ x, Sfun α d Q x ∂(poissonMeasure lam)) - (lam : ℝ) ^ α| * L ^ α := by
          rw [abs_mul, abs_of_nonneg hP0]; gcongr; nlinarith [abs_nonneg ((∫ x, Sfun α d Q x ∂(poissonMeasure lam)) - (lam : ℝ) ^ α)]
      _ ≤ ((40 * L) ^ α * (c * (K : ℝ) ^ (-2 * α)) +
            (40 * L) ^ α * (c * 8 ^ K) * exp (-(20 * L))) * L ^ α := by
          gcongr
          rw [hsplit]
          refine (abs_sub _ _).trans (add_le_add ?_ htail)
          rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by positivity) α)]
          gcongr
      _ = (40 * L) ^ α * (c * (K : ℝ) ^ (-2 * α)) * L ^ α +
            (40 * L) ^ α * (c * 8 ^ K) * exp (-(20 * L)) * L ^ α := by ring
      _ ≤ c * (40 ^ J * 4096 ^ J) + c * (16 * 40 ^ J * J !) := add_le_add hX1 hX2
      _ ≤ c * T ^ (3 * J) := by
          rw [← mul_add]; gcongr
          exact const_A T J (by exact_mod_cast hJ4) le_rfl
  · 
    push Not at hcase
    have hPs := P1_small lam hd hcase
    have hlam1 : (1 : ℝ) ≤ lam := by linarith
    have hIS : |∫ x, Sfun α d Q x ∂(poissonMeasure lam)| ≤ c * (40 * L) ^ α * 16 ^ K := by
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ x, |Sfun α d Q x| ∂(poissonMeasure lam) ≤ ∫ _x, c * (40 * L) ^ α * 16 ^ K ∂(poissonMeasure lam) :=
            integral_mono (integrable_Sfun lam hc hd Q hQ).abs (integrable_const _) hSb
        _ = c * (40 * L) ^ α * 16 ^ K := by simp
    have hexp1 : exp (-(lam : ℝ) / 8) * exp (L / 8) ≤ exp (-L) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
    have hY1 : exp (-(lam : ℝ) / 8) * (c * (40 * L) ^ α * 16 ^ K) * L ^ α ≤ c * (16 * 40 ^ J * J !) := by
      rw [h40L]
      calc exp (-(lam : ℝ) / 8) * (c * (40 ^ α * L ^ α) * 16 ^ K) * L ^ α
          = c * 40 ^ α * (L ^ α * L ^ α) * (exp (-(lam : ℝ) / 8) * 16 ^ K) := by ring
        _ ≤ c * 40 ^ J * (L : ℝ) ^ J * (exp (-(lam : ℝ) / 8) * (16 * exp (L / 8))) := by gcongr
        _ = c * 40 ^ J * 16 * ((L : ℝ) ^ J * (exp (-(lam : ℝ) / 8) * exp (L / 8))) := by ring
        _ ≤ c * 40 ^ J * 16 * ((L : ℝ) ^ J * exp (-L)) := by gcongr
        _ ≤ c * 40 ^ J * 16 * J ! := by gcongr
        _ = c * (16 * 40 ^ J * J !) := by ring
    have hY2 : exp (-(lam : ℝ) / 8) * (lam : ℝ) ^ α * L ^ α ≤ 8 ^ J * J ! := by
      have hLl : L ^ α ≤ (lam : ℝ) ^ α := Real.rpow_le_rpow (by linarith) (by linarith) hα0.le
      have hl2 : (lam : ℝ) ^ α * (lam : ℝ) ^ α ≤ (lam : ℝ) ^ J := by
        rw [← Real.rpow_add (by linarith)]; exact rpow_le_pow_of_le hlam1 (by linarith)
      have h8 := pow_mul_exp_neg_le ((lam : ℝ) / 8) (by positivity) J
      calc exp (-(lam : ℝ) / 8) * (lam : ℝ) ^ α * L ^ α
          ≤ exp (-(lam : ℝ) / 8) * ((lam : ℝ) ^ α * (lam : ℝ) ^ α) := by
            rw [mul_assoc]; gcongr
        _ ≤ exp (-(lam : ℝ) / 8) * (lam : ℝ) ^ J := by gcongr
        _ = 8 ^ J * (((lam : ℝ) / 8) ^ J * exp (-((lam : ℝ) / 8))) := by
            rw [div_pow, neg_div]; field_simp
        _ ≤ 8 ^ J * J ! := by gcongr
    calc |P * ((∫ x, Sfun α d Q x ∂(poissonMeasure lam)) - (lam : ℝ) ^ α)| * L ^ α
        ≤ exp (-(lam : ℝ) / 8) * (c * (40 * L) ^ α * 16 ^ K + (lam : ℝ) ^ α) * L ^ α := by
          gcongr
          rw [abs_mul, abs_of_nonneg hP0]
          refine mul_le_mul hPs ?_ (abs_nonneg _) (by positivity)
          refine (abs_sub _ _).trans (add_le_add hIS ?_)
          rw [abs_of_nonneg (by positivity)]
      _ = exp (-(lam : ℝ) / 8) * (c * (40 * L) ^ α * 16 ^ K) * L ^ α +
            exp (-(lam : ℝ) / 8) * (lam : ℝ) ^ α * L ^ α := by ring
      _ ≤ c * (16 * 40 ^ J * J !) + 8 ^ J * J ! := add_le_add hY1 hY2
      _ ≤ c * T ^ (3 * J) := const_B c T J hc1 (by exact_mod_cast hJ4) le_rfl
lemma const_C (c T : ℝ) (J : ℕ) (hc : 1 ≤ c) (hJ : 4 ≤ J) (hJT : 256 * (J : ℝ) ≤ T) :
    c ^ 2 * (1024 * 1600 ^ J) + 2 * 400 ^ J + 2 * (8 ^ J * (J ! : ℝ)) ≤ c ^ 2 * T ^ (4 * J) := by
  have hJ1 : (4 : ℝ) ≤ J := by exact_mod_cast hJ
  have hT1 : 1024 ≤ T := by linarith
  have hf := fact_le J
  have h8 : (8 : ℝ) ^ J * (J ! : ℝ) ≤ T ^ J := by
    calc (8 : ℝ) ^ J * (J ! : ℝ) ≤ 8 ^ J * (J : ℝ) ^ J := by gcongr
      _ = (8 * J) ^ J := by rw [mul_pow]
      _ ≤ T ^ J := by gcongr; nlinarith
  have hT2 : T ^ (2 * J) = (T ^ 2) ^ J := by rw [pow_mul]
  have h1600 : (1600 : ℝ) ^ J ≤ T ^ (2 * J) := by rw [hT2]; gcongr; nlinarith
  have h400 : (400 : ℝ) ^ J ≤ T ^ (2 * J) := by rw [hT2]; gcongr; nlinarith
  have hJT2 : T ^ J ≤ T ^ (2 * J) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3' : T ^ 2 ≤ T ^ (2 * J) := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : (1048576 : ℝ) ≤ T ^ (2 * J) := by nlinarith
  have hc2 : (1 : ℝ) ≤ c ^ 2 := by nlinarith
  have e : T ^ (4 * J) = T ^ (2 * J) * T ^ (2 * J) := by ring
  have hTJ : (0 : ℝ) ≤ T ^ (2 * J) := by positivity
  have h4 : 1028 * T ^ (2 * J) ≤ T ^ (4 * J) := by rw [e]; nlinarith
  have hA : c ^ 2 * (1024 * 1600 ^ J) ≤ c ^ 2 * (1024 * T ^ (2 * J)) := by gcongr
  nlinarith
lemma small_lam2 {α : ℝ} (hα0 : 0 < α) {d : ℕ} (hd : 1 ≤ d) (lam : ℝ≥0) :
    (∫ y, ind1 d y ∂(poissonMeasure lam)) * (2 * ((lam : ℝ) ^ α) ^ 2) ≤
      (2 * 400 ^ taylorDegree α + 2 * (8 ^ taylorDegree α * ((taylorDegree α) ! : ℝ))) *
        ((logScale d) ^ (2 * α) * (d : ℝ) ^ ((1 : ℝ) / 4)) := by
  obtain ⟨h2a, ha, hJ4⟩ := alpha_le_J hα0
  set J := taylorDegree α with hJdef
  have hL := logScale_ge_one hd
  set L := logScale d with hLdef
  have hl0 : (0 : ℝ) ≤ lam := lam.2
  have hP0 := P1_nonneg lam d
  have hP1 := P1_le_one lam d
  set P := ∫ y, ind1 d y ∂(poissonMeasure lam) with hP
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
  have hL2a1 : (1 : ℝ) ≤ L ^ (2 * α) := Real.one_le_rpow hL (by linarith)
  set A := L ^ (2 * α) * (d : ℝ) ^ ((1 : ℝ) / 4) with hA
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  have hl2 : ((lam : ℝ) ^ α) ^ 2 = (lam : ℝ) ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0]; push_cast; ring_nf
  rw [hl2]
  by_cases hcase : (lam : ℝ) ≤ 20 * L
  · have h1 : (lam : ℝ) ^ (2 * α) ≤ (20 * L) ^ (2 * α) :=
      Real.rpow_le_rpow hl0 hcase (by linarith)
    have h2 : (20 * L) ^ (2 * α) = 20 ^ (2 * α) * L ^ (2 * α) := Real.mul_rpow (by norm_num) (by linarith)
    have h3 : (20 : ℝ) ^ (2 * α) ≤ 400 ^ J := by
      rw [show (400 : ℝ) = 20 ^ 2 by norm_num, ← pow_mul, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num); push_cast; linarith
    have hpos : 0 ≤ (lam : ℝ) ^ (2 * α) := by positivity
    have hk : 0 ≤ 2 * (8 ^ J * (J ! : ℝ)) * A := by positivity
    calc P * (2 * (lam : ℝ) ^ (2 * α)) ≤ 1 * (2 * (lam : ℝ) ^ (2 * α)) := by gcongr
      _ ≤ 2 * (400 ^ J * L ^ (2 * α)) := by
          rw [one_mul]; gcongr; rw [h2] at h1
          nlinarith [mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ L ^ (2 * α))]
      _ ≤ 2 * 400 ^ J * A := by
          rw [hA]; have := mul_le_mul_of_nonneg_left hd1 (by positivity : (0:ℝ) ≤ 400 ^ J * L ^ (2 * α))
          nlinarith
      _ ≤ _ := by nlinarith
  · push Not at hcase
    have hPs := P1_small lam hd hcase
    have hlam1 : (1 : ℝ) ≤ lam := by linarith
    have hl2' : (lam : ℝ) ^ (2 * α) ≤ (lam : ℝ) ^ J := rpow_le_pow_of_le hlam1 (by linarith)
    have h8 := pow_mul_exp_neg_le ((lam : ℝ) / 8) (by positivity) J
    have h9 : exp (-(lam : ℝ) / 8) * (lam : ℝ) ^ J ≤ 8 ^ J * J ! := by
      calc exp (-(lam : ℝ) / 8) * (lam : ℝ) ^ J
          = 8 ^ J * (((lam : ℝ) / 8) ^ J * exp (-((lam : ℝ) / 8))) := by
            rw [div_pow, neg_div]; field_simp
        _ ≤ 8 ^ J * J ! := by gcongr
    have hpos : 0 ≤ (lam : ℝ) ^ (2 * α) := by positivity
    calc P * (2 * (lam : ℝ) ^ (2 * α)) ≤ exp (-(lam : ℝ) / 8) * (2 * (lam : ℝ) ^ J) := by
          gcongr
      _ ≤ 2 * (8 ^ J * J !) := by nlinarith
      _ ≤ 2 * (8 ^ J * J !) * A := by
          have : (0 : ℝ) ≤ 2 * (8 ^ J * J !) := by positivity
          nlinarith
      _ ≤ _ := by
          have : (0 : ℝ) ≤ 2 * 400 ^ J * A := by positivity
          nlinarith
theorem small_mom2 {α c : ℝ} (hα : NonintegerOrder α) (hc : ApproximationConstant α c)
    {d : ℕ} (hd : 1 ≤ d) (Q : Polynomial ℝ) (hQ : IsBestApproximation α (approximationDegree d) Q)
    (lam : ℝ≥0) :
    (∫ y, ind1 d y ∂(poissonMeasure lam)) *
        ∫ x, (Sfun α d Q x - (lam : ℝ) ^ α) ^ 2 ∂(poissonMeasure lam) ≤
      c ^ 2 * (256 * (taylorDegree α : ℝ)) ^ (4 * taylorDegree α) *
        ((logScale d) ^ (2 * α) * (d : ℝ) ^ ((1 : ℝ) / 4)) := by
  have hα0 := hα.1
  obtain ⟨h2a, ha, hJ4⟩ := alpha_le_J hα0
  set J := taylorDegree α with hJdef
  have hL := logScale_ge_one hd
  set L := logScale d with hLdef
  set K := approximationDegree d with hKdef
  obtain ⟨-, h16K, h256K⟩ := K_props hd
  rw [← hKdef] at h16K h256K
  have hc1 : 1 ≤ c := hc.1
  have hl0 : (0 : ℝ) ≤ lam := lam.2
  set T := 256 * (J : ℝ) with hT
  have hP0 := P1_nonneg lam d
  have hP1 := P1_le_one lam d
  set P := ∫ y, ind1 d y ∂(poissonMeasure lam) with hP
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
  have hL2a1 : (1 : ℝ) ≤ L ^ (2 * α) := Real.one_le_rpow hL (by linarith)
  set A := L ^ (2 * α) * (d : ℝ) ^ ((1 : ℝ) / 4) with hA
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  have hLa2 : (L ^ α) ^ 2 = L ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; push_cast; ring_nf
  have h40 : (40 : ℝ) ^ α ≤ 40 ^ J := rpow_le_pow_of_le (by norm_num) ha
  set B := c * (40 * L) ^ α * 16 ^ K with hB
  have hSb := Sfun_bound hc hd Q hQ
  have hpt : ∀ x, (Sfun α d Q x - (lam : ℝ) ^ α) ^ 2 ≤ 2 * B ^ 2 + 2 * ((lam : ℝ) ^ α) ^ 2 := by
    intro x
    have h := hSb x
    rw [← hLdef, ← hKdef, ← hB] at h
    have : Sfun α d Q x ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    nlinarith [sq_nonneg (Sfun α d Q x + (lam : ℝ) ^ α)]
  have hint : ∫ x, (Sfun α d Q x - (lam : ℝ) ^ α) ^ 2 ∂(poissonMeasure lam) ≤
      2 * B ^ 2 + 2 * ((lam : ℝ) ^ α) ^ 2 := by
    calc ∫ x, (Sfun α d Q x - (lam : ℝ) ^ α) ^ 2 ∂(poissonMeasure lam)
        ≤ ∫ _x, 2 * B ^ 2 + 2 * ((lam : ℝ) ^ α) ^ 2 ∂(poissonMeasure lam) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
            (integrable_const _) (Filter.Eventually.of_forall hpt)
      _ = _ := by simp
  have hB2 : 2 * B ^ 2 ≤ c ^ 2 * (1024 * 1600 ^ J) * A := by
    have e1 : B ^ 2 = c ^ 2 * ((40 : ℝ) ^ α) ^ 2 * L ^ (2 * α) * 256 ^ K := by
      rw [hB, Real.mul_rpow (by norm_num) (by linarith), ← hLa2,
        show (256 : ℝ) ^ K = (16 ^ K) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring
    have e2 : ((40 : ℝ) ^ α) ^ 2 ≤ 1600 ^ J := by
      calc ((40 : ℝ) ^ α) ^ 2 ≤ ((40 : ℝ) ^ J) ^ 2 := by gcongr
        _ = 1600 ^ J := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e1, hA]
    calc 2 * (c ^ 2 * ((40 : ℝ) ^ α) ^ 2 * L ^ (2 * α) * 256 ^ K)
        ≤ 2 * (c ^ 2 * 1600 ^ J * L ^ (2 * α) * (512 * (d : ℝ) ^ ((1 : ℝ) / 4))) := by gcongr
      _ = c ^ 2 * (1024 * 1600 ^ J) * (L ^ (2 * α) * (d : ℝ) ^ ((1 : ℝ) / 4)) := by ring
  have hlam2 := small_lam2 hα0 hd lam
  rw [← hJdef, ← hLdef, ← hP, ← hA] at hlam2
  calc P * ∫ x, (Sfun α d Q x - (lam : ℝ) ^ α) ^ 2 ∂(poissonMeasure lam)
      ≤ P * (2 * B ^ 2 + 2 * ((lam : ℝ) ^ α) ^ 2) := by gcongr
    _ = P * (2 * B ^ 2) + P * (2 * ((lam : ℝ) ^ α) ^ 2) := by ring
    _ ≤ 1 * (2 * B ^ 2) + (2 * 400 ^ J + 2 * (8 ^ J * (J ! : ℝ))) * A := by
        gcongr
    _ ≤ c ^ 2 * (1024 * 1600 ^ J) * A + (2 * 400 ^ J + 2 * (8 ^ J * (J ! : ℝ))) * A := by
        rw [one_mul]; gcongr
    _ = (c ^ 2 * (1024 * 1600 ^ J) + 2 * 400 ^ J + 2 * (8 ^ J * (J ! : ℝ))) * A := by ring
    _ ≤ c ^ 2 * T ^ (4 * J) * A := by
        gcongr; exact const_C c T J hc1 (by exact_mod_cast hJ4) le_rfl
end CBV
namespace CBV
open WangRenyiEntropy.Noninteger MeasureTheory ProbabilityTheory Real
open scoped NNReal Nat
lemma falling_eval (x : ℝ) (k : ℕ) : (descPochhammer ℝ k).eval x = falling x k := by
  rw [descPochhammer_eval_eq_prod_range]; rfl
lemma iterDeriv_rpow (α t : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => x ^ α) t = falling α k * t ^ (α - k) := by
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_rpow_const, falling_eval]
lemma taylor_rpow {α Y lam a : ℝ} (J : ℕ) (ha : 0 < a) (haY : a ≤ Y) (hal : a ≤ lam)
    (hαJ : α ≤ J + 1) :
    |lam ^ α - ∑ k ∈ Finset.range (J + 1), realBinomial α k * Y ^ (α - k) * (lam - Y) ^ k| ≤
      |falling α (J + 1)| / ((J + 1)! : ℝ) * a ^ (α - (J + 1)) * |lam - Y| ^ (J + 1) := by
  have hY : 0 < Y := lt_of_lt_of_le ha haY
  rcases eq_or_ne Y lam with h | hne
  · subst h
    rw [Finset.sum_range_succ']
    simp only [sub_self, ne_eq, Nat.add_one_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Finset.sum_const_zero, zero_add, CharP.cast_eq_zero, sub_zero, pow_zero, mul_one]
    simp [realBinomial, falling]
  · have hcd : ContDiffOn ℝ (J + 1) (fun t : ℝ => t ^ α) (Set.uIcc Y lam) := fun t ht =>
      (Real.contDiffAt_rpow_const_of_ne (ne_of_gt (lt_of_lt_of_le
        (lt_of_lt_of_le ha (le_inf haY hal)) ht.1))).contDiffWithinAt
    obtain ⟨ξ, hξ, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne hcd
    have hsum : taylorWithinEval (fun t : ℝ => t ^ α) J (Set.uIcc Y lam) Y lam =
        ∑ k ∈ Finset.range (J + 1), realBinomial α k * Y ^ (α - k) * (lam - Y) ^ k := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
        (Real.contDiffAt_rpow_const_of_ne hY.ne') Set.left_mem_uIcc, iterDeriv_rpow,
        smul_eq_mul, realBinomial]
      field_simp
    rw [← hsum, heq, iterDeriv_rpow]
    have hξa : a ≤ ξ := le_trans (le_inf haY hal) hξ.1.le
    have hξ0 : 0 < ξ := lt_of_lt_of_le ha hξa
    have hpow : ξ ^ (α - ((J + 1 : ℕ) : ℝ)) ≤ a ^ (α - (J + 1)) := by
      push_cast
      exact Real.rpow_le_rpow_of_nonpos ha hξa (by linarith)
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hξ0 _), abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < ((J + 1)! : ℝ))]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
    gcongr
noncomputable def acoef (α : ℝ) (y : ℕ) (r : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (taylorDegree α + 1),
    realBinomial α j * ((j.choose r : ℝ) * (-1 : ℝ) ^ (j - r) * Real.rpow y (α - r))
noncomputable def Hfun (α : ℝ) (x y : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (taylorDegree α + 1), acoef α y r * falling x r
lemma largeEstimate_eq (α n : ℝ) (x y : ℕ) :
    largeEstimate α n x y = Real.rpow n (-α) * Hfun α x y := by
  unfold largeEstimate Hfun acoef
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ taylorDegree α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Finset.mul_sum]
  simp only [mul_assoc]
  apply Finset.sum_subset
  · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
  · intro r _ hr
    simp only [Finset.mem_range, not_lt] at hr
    rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
noncomputable def Gp (a : ℕ → ℝ) (N : ℕ) (x : ℕ) : ℝ := ∑ r ∈ Finset.range N, a r * falling x r
lemma integrable_Gp (lam : ℝ≥0) (a : ℕ → ℝ) (N : ℕ) :
    Integrable (fun x => Gp a N x) (poissonMeasure lam) :=
  integrable_finsetSum _ fun r _ => (integrable_falling lam r).const_mul _
lemma integral_Gp (lam : ℝ≥0) (a : ℕ → ℝ) (N : ℕ) :
    ∫ x, Gp a N x ∂(poissonMeasure lam) = ∑ r ∈ Finset.range N, a r * (lam : ℝ) ^ r := by
  unfold Gp
  rw [integral_finsetSum _ fun r _ => (integrable_falling lam r).const_mul _]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [integral_const_mul, integral_falling]
lemma Gp_sq (a : ℕ → ℝ) (N : ℕ) (x : ℕ) : Gp a N x ^ 2 =
    ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, a r * a s * (falling x r * falling x s) := by
  unfold Gp; rw [sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
lemma integrable_Gp_sq (lam : ℝ≥0) (a : ℕ → ℝ) (N : ℕ) :
    Integrable (fun x => Gp a N x ^ 2) (poissonMeasure lam) := by
  simp_rw [Gp_sq]
  exact integrable_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
    (integrable_falling_mul lam r s).const_mul _
lemma integrable_Gp_sub_sq (lam : ℝ≥0) (a : ℕ → ℝ) (N : ℕ) (c : ℝ) :
    Integrable (fun x => (Gp a N x - c) ^ 2) (poissonMeasure lam) := by
  have : (fun x => (Gp a N x - c) ^ 2) = fun x => Gp a N x ^ 2 + (-2 * c) * Gp a N x + c ^ 2 := by
    funext x; ring
  rw [this]
  exact ((integrable_Gp_sq lam a N).add ((integrable_Gp lam a N).const_mul _)).add
    (integrable_const _)
lemma integral_Gp_sub_sq (lam : ℝ≥0) (a : ℕ → ℝ) (N : ℕ) (c : ℝ) :
    ∫ x, (Gp a N x - c) ^ 2 ∂(poissonMeasure lam) =
      (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, a r * a s *
        ((∫ x, falling (x : ℝ) r * falling (x : ℝ) s ∂(poissonMeasure lam)) - (lam : ℝ) ^ (r + s))) +
      ((∑ r ∈ Finset.range N, a r * (lam : ℝ) ^ r) - c) ^ 2 := by
  have : (fun x => (Gp a N x - c) ^ 2) = fun x => Gp a N x ^ 2 + (-2 * c) * Gp a N x + c ^ 2 := by
    funext x; ring
  have hI : ∫ x, (Gp a N x ^ 2 + (-2 * c) * Gp a N x + c ^ 2) ∂(poissonMeasure lam) =
      (∫ x, Gp a N x ^ 2 ∂(poissonMeasure lam)) + (-2 * c) * (∫ x, Gp a N x ∂(poissonMeasure lam))
        + c ^ 2 := by
    rw [integral_add, integral_add, integral_const_mul]
    · simp
    · exact integrable_Gp_sq lam a N
    · exact (integrable_Gp lam a N).const_mul _
    · exact (integrable_Gp_sq lam a N).add ((integrable_Gp lam a N).const_mul _)
    · exact integrable_const _
  rw [this, hI, integral_Gp]
  simp_rw [Gp_sq]
  rw [integral_finsetSum _ fun r _ => integrable_finsetSum _ fun s _ =>
    (integrable_falling_mul lam r s).const_mul _]
  simp_rw [integral_finsetSum _ fun s _ => (integrable_falling_mul lam _ s).const_mul _,
    integral_const_mul]
  have hm : (∑ r ∈ Finset.range N, a r * (lam : ℝ) ^ r) ^ 2 =
      ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, a r * a s * (lam : ℝ) ^ (r + s) := by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have hsplit : (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, a r * a s *
        ((∫ x, falling (x : ℝ) r * falling (x : ℝ) s ∂(poissonMeasure lam)) - (lam : ℝ) ^ (r + s))) =
      (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, a r * a s *
        (∫ x, falling (x : ℝ) r * falling (x : ℝ) s ∂(poissonMeasure lam))) -
      ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, a r * a s * (lam : ℝ) ^ (r + s) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => by ring
  rw [hsplit, ← hm]
  ring
lemma var_Gp_bound (lam : ℝ≥0) (hl : 1 ≤ (lam : ℝ)) (a : ℕ → ℝ) (N : ℕ) (A : ℝ)
    (hA : ∀ r < N, |a r| * (lam : ℝ) ^ r ≤ A) :
    |∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, a r * a s *
        ((∫ x, falling (x : ℝ) r * falling (x : ℝ) s ∂(poissonMeasure lam)) - (lam : ℝ) ^ (r + s))|
      * lam ≤ (N : ℝ) ^ 2 * ((1 + N) ^ N * A ^ 2) := by
  have hl0 : (0 : ℝ) < lam := by linarith
  have hterm : ∀ r ∈ Finset.range N, ∀ s ∈ Finset.range N,
      |a r * a s * ((∫ x, falling (x : ℝ) r * falling (x : ℝ) s ∂(poissonMeasure lam)) -
        (lam : ℝ) ^ (r + s))| * lam ≤ (1 + N) ^ N * A ^ 2 := by
    intro r hr s hs
    have hr' := Finset.mem_range.mp hr
    have hs' := Finset.mem_range.mp hs
    have h1 := integral_falling_mul_sub lam hl r s
    have hAr := hA r hr'
    have hAs := hA s hs'
    have hA0 : 0 ≤ A := le_trans (by positivity) hAr
    have hrs : (1 + (r : ℝ)) ^ s ≤ (1 + N) ^ N := by
      calc (1 + (r : ℝ)) ^ s ≤ (1 + N) ^ s := by gcongr
        _ ≤ (1 + N) ^ N := pow_le_pow_right₀ (by linarith [(N.cast_nonneg : (0:ℝ) ≤ N)]) hs'.le
    rw [abs_mul, abs_mul, mul_assoc]
    calc |a r| * |a s| * (|(∫ x, falling (x : ℝ) r * falling (x : ℝ) s ∂(poissonMeasure lam)) -
          (lam : ℝ) ^ (r + s)| * lam)
        ≤ |a r| * |a s| * ((1 + r) ^ s * (lam : ℝ) ^ (r + s)) := by gcongr
      _ = (1 + (r : ℝ)) ^ s * ((|a r| * (lam : ℝ) ^ r) * (|a s| * (lam : ℝ) ^ s)) := by ring
      _ ≤ (1 + N) ^ N * (A * A) := by
          gcongr
      _ = (1 + N) ^ N * A ^ 2 := by ring
  calc |∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, a r * a s *
        ((∫ x, falling (x : ℝ) r * falling (x : ℝ) s ∂(poissonMeasure lam)) - (lam : ℝ) ^ (r + s))| * lam
      ≤ (∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, |a r * a s *
        ((∫ x, falling (x : ℝ) r * falling (x : ℝ) s ∂(poissonMeasure lam)) - (lam : ℝ) ^ (r + s))|) * lam := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ =>
          Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, |a r * a s *
        ((∫ x, falling (x : ℝ) r * falling (x : ℝ) s ∂(poissonMeasure lam)) - (lam : ℝ) ^ (r + s))| * lam := by
        rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]
    _ ≤ ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, (1 + (N : ℝ)) ^ N * A ^ 2 :=
        Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => hterm r hr s hs
    _ = (N : ℝ) ^ 2 * ((1 + N) ^ N * A ^ 2) := by simp; ring
lemma Hfun_eq_Gp (α : ℝ) (x y : ℕ) : Hfun α x y = Gp (acoef α y) (taylorDegree α + 1) x := rfl
noncomputable def Bc (α : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (taylorDegree α + 1), |realBinomial α j| * 2 ^ j
lemma Bc_nonneg (α : ℝ) : 0 ≤ Bc α := Finset.sum_nonneg fun j _ => by positivity
lemma acoef_abs_le (α : ℝ) (y r : ℕ) (w B : ℝ) (hw : 0 ≤ w)
    (hB : |Real.rpow y (α - r)| * w ≤ B) :
    |acoef α y r| * w ≤ Bc α * B := by
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  unfold acoef Bc
  rw [Finset.sum_mul]
  calc |∑ j ∈ Finset.range (taylorDegree α + 1),
        realBinomial α j * ((j.choose r : ℝ) * (-1 : ℝ) ^ (j - r) * Real.rpow y (α - r))| * w
      ≤ (∑ j ∈ Finset.range (taylorDegree α + 1),
        |realBinomial α j * ((j.choose r : ℝ) * (-1 : ℝ) ^ (j - r) * Real.rpow y (α - r))|) * w := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (taylorDegree α + 1),
        |realBinomial α j| * ((j.choose r : ℝ) * (|Real.rpow y (α - r)| * w)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j.choose r : ℕ))]
        ring
    _ ≤ ∑ j ∈ Finset.range (taylorDegree α + 1), |realBinomial α j| * 2 ^ j * B := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hc : ((j.choose r : ℕ) : ℝ) ≤ 2 ^ j := by exact_mod_cast Nat.choose_le_two_pow j r
        rw [mul_assoc]
        gcongr
lemma rpow_nat_le (y : ℕ) {t : ℝ} {J : ℕ} (ht : t ≤ J) :
    |Real.rpow y t| ≤ (1 + (y : ℝ)) ^ J := by
  rw [Real.rpow_eq_pow]
  rcases Nat.eq_zero_or_pos y with h | h
  · subst h
    simp only [Nat.cast_zero, add_zero, one_pow]
    rw [abs_of_nonneg (Real.zero_rpow_nonneg t)]
    exact Real.zero_rpow_le_one t
  · have hy : (1 : ℝ) ≤ y := by exact_mod_cast h
    rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) t)]
    calc (y : ℝ) ^ t ≤ (y : ℝ) ^ (J : ℝ) := Real.rpow_le_rpow_of_exponent_le hy ht
      _ = (y : ℝ) ^ J := Real.rpow_natCast _ _
      _ ≤ (1 + (y : ℝ)) ^ J := by gcongr; linarith
lemma acoef_crude {α : ℝ} (hα : 0 < α) (y r : ℕ) :
    |acoef α y r| ≤ Bc α * (1 + (y : ℝ)) ^ taylorDegree α := by
  have h := acoef_abs_le α y r 1 ((1 + (y : ℝ)) ^ taylorDegree α) zero_le_one (by
    rw [mul_one]; refine rpow_nat_le y (J := taylorDegree α) ?_
    have := taylorDegree_ge α
    have : (0 : ℝ) ≤ r := r.cast_nonneg
    linarith)
  simpa using h
lemma acoef_mid {α : ℝ} (hα : 0 < α) (y r : ℕ) (lam : ℝ) (hl : 0 < lam)
    (h1 : lam / 2 ≤ y) (h2 : (y : ℝ) ≤ 2 * lam) (hr : r ≤ taylorDegree α) :
    |acoef α y r| * lam ^ r ≤ Bc α * (4 ^ taylorDegree α * lam ^ α) := by
  have hY : (0 : ℝ) < y := by linarith
  have hJ := taylorDegree_ge α
  refine acoef_abs_le α y r _ _ (by positivity) ?_
  rw [Real.rpow_eq_pow, abs_of_nonneg (Real.rpow_nonneg hY.le _)]
  rw [Real.rpow_sub hY, Real.rpow_natCast]
  have hYa : (y : ℝ) ^ α ≤ 2 ^ taylorDegree α * lam ^ α := by
    calc (y : ℝ) ^ α ≤ (2 * lam) ^ α := Real.rpow_le_rpow hY.le h2 hα.le
      _ = 2 ^ α * lam ^ α := Real.mul_rpow (by norm_num) hl.le
      _ ≤ 2 ^ taylorDegree α * lam ^ α := by
          gcongr; exact rpow_le_pow_of_le (by norm_num) (by linarith)
  have hq : lam ^ r / (y : ℝ) ^ r ≤ 2 ^ taylorDegree α := by
    rw [← div_pow]
    calc (lam / y) ^ r ≤ 2 ^ r := by
          gcongr; rw [div_le_iff₀ hY]; linarith
      _ ≤ 2 ^ taylorDegree α := pow_le_pow_right₀ (by norm_num) hr
  calc (y : ℝ) ^ α / (y : ℝ) ^ r * lam ^ r = (y : ℝ) ^ α * (lam ^ r / (y : ℝ) ^ r) := by ring
    _ ≤ (2 ^ taylorDegree α * lam ^ α) * 2 ^ taylorDegree α := by gcongr
    _ = 4 ^ taylorDegree α * lam ^ α := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
lemma mfun_eq (α : ℝ) (y : ℕ) (lam : ℝ) (hY : (0 : ℝ) < y) :
    ∑ r ∈ Finset.range (taylorDegree α + 1), acoef α y r * lam ^ r =
      ∑ j ∈ Finset.range (taylorDegree α + 1),
        realBinomial α j * (y : ℝ) ^ (α - j) * (lam - y) ^ j := by
  unfold acoef
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ taylorDegree α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : ∑ r ∈ Finset.range (taylorDegree α + 1),
      realBinomial α j * ((j.choose r : ℝ) * (-1 : ℝ) ^ (j - r) * Real.rpow y (α - r)) * lam ^ r =
      ∑ r ∈ Finset.range (j + 1),
      realBinomial α j * ((j.choose r : ℝ) * (-1 : ℝ) ^ (j - r) * Real.rpow y (α - r)) * lam ^ r := by
    symm
    apply Finset.sum_subset
    · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
    · intro r _ hr
      simp only [Finset.mem_range, not_lt] at hr
      rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  rw [hsub, show lam - (y : ℝ) = lam + -(y : ℝ) by ring, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : m ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpow : Real.rpow y (α - m) = (y : ℝ) ^ (α - j) * (y : ℝ) ^ (j - m) := by
    rw [Real.rpow_eq_pow, ← Real.rpow_natCast, ← Real.rpow_add hY, Nat.cast_sub hm']
    ring_nf
  rw [hpow, neg_pow]
  ring
lemma mfun_taylor {α : ℝ} (hα : 0 < α) (y : ℕ) (lam : ℝ) (hl : 0 < lam)
    (h1 : lam / 2 ≤ y) :
    |∑ r ∈ Finset.range (taylorDegree α + 1), acoef α y r * lam ^ r - lam ^ α| ≤
      |falling α (taylorDegree α + 1)| * 2 ^ (taylorDegree α + 1) *
        lam ^ (α - (taylorDegree α + 1)) * |(y : ℝ) - lam| ^ (taylorDegree α + 1) := by
  have hY : (0 : ℝ) < y := by linarith
  have hJ := taylorDegree_ge α
  rw [mfun_eq α y lam hY, abs_sub_comm]
  have ht := taylor_rpow (α := α) (Y := y) (lam := lam) (a := lam / 2) (taylorDegree α)
    (by positivity) h1 (by linarith) (by linarith)
  refine ht.trans ?_
  rw [abs_sub_comm lam]
  have hf : (1 : ℝ) ≤ ((taylorDegree α + 1)! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdiv : |falling α (taylorDegree α + 1)| / ((taylorDegree α + 1)! : ℝ) ≤
      |falling α (taylorDegree α + 1)| := div_le_self (abs_nonneg _) hf
  have hp : (lam / 2) ^ (α - (taylorDegree α + 1)) ≤ 2 ^ (taylorDegree α + 1) *
      lam ^ (α - (taylorDegree α + 1)) := by
    rw [Real.div_rpow hl.le (by norm_num), div_eq_mul_inv, mul_comm, ← Real.rpow_neg (by norm_num)]
    gcongr
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast; linarith
  have h0 : 0 ≤ (lam / 2) ^ (α - (taylorDegree α + 1)) := by positivity
  calc |falling α (taylorDegree α + 1)| / ((taylorDegree α + 1)! : ℝ) *
        (lam / 2) ^ (α - (taylorDegree α + 1)) * |(y : ℝ) - lam| ^ (taylorDegree α + 1)
      ≤ |falling α (taylorDegree α + 1)| * (2 ^ (taylorDegree α + 1) *
        lam ^ (α - (taylorDegree α + 1))) * |(y : ℝ) - lam| ^ (taylorDegree α + 1) := by
        gcongr
    _ = _ := by ring
lemma cmom (lam : ℝ≥0) (hl : 1 ≤ (lam : ℝ)) (q : ℕ) (hq : 1 ≤ q) :
    Integrable (fun x : ℕ => |(x : ℝ) - lam| ^ q) (poissonMeasure lam) ∧
    ∫ x, |(x : ℝ) - lam| ^ q ∂(poissonMeasure lam) ≤ (2 * q : ℝ) ^ q * (lam : ℝ) ^ ((q : ℝ) / 2) := by
  have h := poisson_inequalities lam q hq 1 (1 / 2) one_pos (by norm_num) (by norm_num)
  exact ⟨h.2.1, h.2.2.2.2.1 hl⟩
noncomputable def ind21 (lam : ℝ) (d y : ℕ) : ℝ :=
  if 10 * logScale d < (y : ℝ) ∧ |(y : ℝ) - lam| ≤ lam / 2 then 1 else 0
noncomputable def mval (α lam : ℝ) (y : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (taylorDegree α + 1), acoef α y r * lam ^ r
lemma ind21_zero {lam : ℝ} {d : ℕ} (hd : 1 ≤ d) (h : lam < logScale d) (y : ℕ) :
    ind21 lam d y = 0 := by
  have hL := logScale_ge_one hd
  unfold ind21; rw [if_neg]
  rintro ⟨h1, h2⟩
  have := (abs_le.mp h2).2
  linarith
lemma ind21_nonneg (lam : ℝ) (d y : ℕ) : 0 ≤ ind21 lam d y := by
  unfold ind21; split_ifs <;> norm_num
theorem bias21 {α : ℝ} (hα : 0 < α) {d : ℕ} (hd : 1 ≤ d) (lam : ℝ≥0) :
    (∫ y, ind21 lam d y * |mval α lam y - (lam : ℝ) ^ α| ∂(poissonMeasure lam)) *
        (logScale d) ^ α ≤
      |falling α (taylorDegree α + 1)| * 2 ^ (taylorDegree α + 1) *
        (2 * (taylorDegree α + 1 : ℕ) : ℝ) ^ (taylorDegree α + 1) := by
  have hJ := taylorDegree_ge α
  set J := taylorDegree α with hJdef
  have hL := logScale_ge_one hd
  set L := logScale d with hLdef
  have hR0 : 0 ≤ |falling α (J + 1)| * 2 ^ (J + 1) * (2 * (J + 1 : ℕ) : ℝ) ^ (J + 1) := by positivity
  by_cases hlam : (lam : ℝ) < L
  · have : (fun y => ind21 lam d y * |mval α lam y - (lam : ℝ) ^ α|) = fun _ => 0 := by
      funext y; rw [ind21_zero hd hlam y, zero_mul]
    rw [this]; simpa using hR0
  push Not at hlam
  have hl1 : (1 : ℝ) ≤ lam := le_trans hL hlam
  have hl0 : (0 : ℝ) < lam := by linarith
  obtain ⟨hint, hmom⟩ := cmom lam hl1 (J + 1) (by omega)
  set C := |falling α (J + 1)| * 2 ^ (J + 1) * (lam : ℝ) ^ (α - (J + 1)) with hC
  have hpt : ∀ y : ℕ, ind21 lam d y * |mval α lam y - (lam : ℝ) ^ α| ≤
      C * |(y : ℝ) - lam| ^ (J + 1) := by
    intro y
    unfold ind21
    split_ifs with h
    · rw [one_mul]
      have h1 : (lam : ℝ) / 2 ≤ y := by have := (abs_le.mp h.2).1; linarith
      exact mfun_taylor hα y lam hl0 h1
    · rw [zero_mul]; positivity
  have hI : ∫ y, ind21 lam d y * |mval α lam y - (lam : ℝ) ^ α| ∂(poissonMeasure lam) ≤
      C * ((2 * (J + 1 : ℕ) : ℝ) ^ (J + 1) * (lam : ℝ) ^ (((J + 1 : ℕ) : ℝ) / 2)) := by
    calc ∫ y, ind21 lam d y * |mval α lam y - (lam : ℝ) ^ α| ∂(poissonMeasure lam)
        ≤ ∫ y, C * |(y : ℝ) - lam| ^ (J + 1) ∂(poissonMeasure lam) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
            mul_nonneg (ind21_nonneg _ _ _) (abs_nonneg _)) (hint.const_mul C)
            (Filter.Eventually.of_forall hpt)
      _ = C * ∫ y, |(y : ℝ) - lam| ^ (J + 1) ∂(poissonMeasure lam) := integral_const_mul _ _
      _ ≤ _ := by gcongr
  have hexp : (lam : ℝ) ^ (α - (J + 1)) * (lam : ℝ) ^ (((J + 1 : ℕ) : ℝ) / 2) * L ^ α ≤ 1 := by
    rw [← Real.rpow_add hl0]
    have h1 : (lam : ℝ) ^ (α - (J + 1) + ((J + 1 : ℕ) : ℝ) / 2) ≤ (lam : ℝ) ^ (-α) := by
      apply Real.rpow_le_rpow_of_exponent_le hl1; push_cast; linarith
    have h2 : (lam : ℝ) ^ (-α) * L ^ α ≤ 1 := by
      rw [Real.rpow_neg hl0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hl0 _), mul_one]
      exact Real.rpow_le_rpow (by linarith) hlam hα.le
    calc (lam : ℝ) ^ (α - (J + 1) + ((J + 1 : ℕ) : ℝ) / 2) * L ^ α ≤ (lam : ℝ) ^ (-α) * L ^ α := by
          gcongr
      _ ≤ 1 := h2
  have hLa : 0 ≤ L ^ α := by positivity
  calc (∫ y, ind21 lam d y * |mval α lam y - (lam : ℝ) ^ α| ∂(poissonMeasure lam)) * L ^ α
      ≤ C * ((2 * (J + 1 : ℕ) : ℝ) ^ (J + 1) * (lam : ℝ) ^ (((J + 1 : ℕ) : ℝ) / 2)) * L ^ α := by
        gcongr
    _ = |falling α (J + 1)| * 2 ^ (J + 1) * (2 * (J + 1 : ℕ) : ℝ) ^ (J + 1) *
          ((lam : ℝ) ^ (α - (J + 1)) * (lam : ℝ) ^ (((J + 1 : ℕ) : ℝ) / 2) * L ^ α) := by
        rw [hC]; ring
    _ ≤ |falling α (J + 1)| * 2 ^ (J + 1) * (2 * (J + 1 : ℕ) : ℝ) ^ (J + 1) * 1 := by gcongr
    _ = _ := mul_one _
noncomputable def E2 (α lam : ℝ) (y : ℕ) : ℝ :=
  ∫ x, (Hfun α x y - lam ^ α) ^ 2 ∂(poissonMeasure (Real.toNNReal lam))
noncomputable def C21 (α : ℝ) : ℝ :=
  ((taylorDegree α + 1 : ℕ) : ℝ) ^ 2 * ((1 + ((taylorDegree α + 1 : ℕ) : ℝ)) ^ (taylorDegree α + 1) *
      (Bc α * 4 ^ taylorDegree α) ^ 2) +
    (|falling α (taylorDegree α + 1)| * 2 ^ (taylorDegree α + 1)) ^ 2 *
      (2 * ((2 * taylorDegree α + 2 : ℕ) : ℝ)) ^ (2 * taylorDegree α + 2)
lemma E2_split (α : ℝ) (lam : ℝ≥0) (y : ℕ) :
    E2 α lam y = (∑ r ∈ Finset.range (taylorDegree α + 1), ∑ s ∈ Finset.range (taylorDegree α + 1),
        acoef α y r * acoef α y s *
        ((∫ x, falling (x : ℝ) r * falling (x : ℝ) s ∂(poissonMeasure lam)) - (lam : ℝ) ^ (r + s))) +
      (mval α lam y - (lam : ℝ) ^ α) ^ 2 := by
  unfold E2 mval
  rw [Real.toNNReal_coe]
  simp_rw [Hfun_eq_Gp]
  exact integral_Gp_sub_sq lam _ _ _
theorem mom21 {α : ℝ} (hα : 0 < α) {d : ℕ} (hd : 1 ≤ d) (lam : ℝ≥0) :
    ∫ y, ind21 lam d y * E2 α lam y ∂(poissonMeasure lam) ≤ C21 α * (lam : ℝ) ^ (2 * α - 1) := by
  have hJ := taylorDegree_ge α
  set J := taylorDegree α with hJdef
  have hL := logScale_ge_one hd
  set L := logScale d with hLdef
  have hC0 : 0 ≤ C21 α := by unfold C21; have := Bc_nonneg α; positivity
  by_cases hlam : (lam : ℝ) < L
  · have : (fun y => ind21 lam d y * E2 α lam y) = fun _ => 0 := by
      funext y; rw [ind21_zero hd hlam y, zero_mul]
    rw [this]; simp only [integral_zero]; positivity
  push Not at hlam
  have hl1 : (1 : ℝ) ≤ lam := le_trans hL hlam
  have hl0 : (0 : ℝ) < lam := by linarith
  obtain ⟨hint, hmom⟩ := cmom lam hl1 (2 * J + 2) (by omega)
  set CV := ((J + 1 : ℕ) : ℝ) ^ 2 * ((1 + ((J + 1 : ℕ) : ℝ)) ^ (J + 1) *
      (Bc α * 4 ^ J) ^ 2) with hCV
  set CT := |falling α (J + 1)| * 2 ^ (J + 1) with hCT
  have hla2 : ((lam : ℝ) ^ α) ^ 2 = (lam : ℝ) ^ (2 * α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]; push_cast; ring_nf
  have hl2a1 : (lam : ℝ) ^ (2 * α - 1) = (lam : ℝ) ^ (2 * α) / lam := by
    rw [Real.rpow_sub_one hl0.ne']
  have hpt : ∀ y : ℕ, ind21 lam d y * E2 α lam y ≤
      CV * (lam : ℝ) ^ (2 * α - 1) +
        CT ^ 2 * ((lam : ℝ) ^ (α - (J + 1))) ^ 2 * |(y : ℝ) - lam| ^ (2 * J + 2) := by
    intro y
    unfold ind21
    split_ifs with h
    · rw [one_mul, E2_split]
      have h1 : (lam : ℝ) / 2 ≤ y := by have := (abs_le.mp h.2).1; linarith
      have h2 : (y : ℝ) ≤ 2 * lam := by have := (abs_le.mp h.2).2; linarith
      have hV := var_Gp_bound lam hl1 (acoef α y) (J + 1) (Bc α * (4 ^ J * (lam : ℝ) ^ α))
        (fun r hr => acoef_mid hα y r lam hl0 h1 h2 (by omega))
      have hT := mfun_taylor hα y lam hl0 h1
      rw [← hJdef] at hT
      have hV' : (∑ r ∈ Finset.range (J + 1), ∑ s ∈ Finset.range (J + 1),
          acoef α y r * acoef α y s *
          ((∫ x, falling (x : ℝ) r * falling (x : ℝ) s ∂(poissonMeasure lam)) - (lam : ℝ) ^ (r + s)))
          ≤ CV * (lam : ℝ) ^ (2 * α - 1) := by
        refine (le_abs_self _).trans ?_
        rw [hl2a1, mul_div_assoc', le_div_iff₀ hl0]
        refine hV.trans (le_of_eq ?_)
        rw [hCV, ← hla2]; push_cast; ring
      have hT' : (mval α lam y - (lam : ℝ) ^ α) ^ 2 ≤
          CT ^ 2 * ((lam : ℝ) ^ (α - (J + 1))) ^ 2 * |(y : ℝ) - lam| ^ (2 * J + 2) := by
        rw [← sq_abs]
        have := pow_le_pow_left₀ (abs_nonneg _) hT 2
        unfold mval
        refine this.trans (le_of_eq ?_)
        rw [hCT, show 2 * J + 2 = (J + 1) * 2 by ring, pow_mul]
        ring
      exact add_le_add hV' hT'
    · rw [zero_mul]; positivity
  have hint2 : Integrable (fun y : ℕ => CV * (lam : ℝ) ^ (2 * α - 1) +
      CT ^ 2 * ((lam : ℝ) ^ (α - (J + 1))) ^ 2 * |(y : ℝ) - lam| ^ (2 * J + 2)) (poissonMeasure lam) :=
    (integrable_const _).add (hint.const_mul _)
  have hE2nn : ∀ y, 0 ≤ E2 α lam y := fun y => integral_nonneg fun x => sq_nonneg _
  calc ∫ y, ind21 lam d y * E2 α lam y ∂(poissonMeasure lam)
      ≤ ∫ y, (CV * (lam : ℝ) ^ (2 * α - 1) +
        CT ^ 2 * ((lam : ℝ) ^ (α - (J + 1))) ^ 2 * |(y : ℝ) - lam| ^ (2 * J + 2)) ∂(poissonMeasure lam) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
          mul_nonneg (ind21_nonneg _ _ _) (hE2nn y)) hint2 (Filter.Eventually.of_forall hpt)
    _ = CV * (lam : ℝ) ^ (2 * α - 1) + CT ^ 2 * ((lam : ℝ) ^ (α - (J + 1))) ^ 2 *
          ∫ y, |(y : ℝ) - lam| ^ (2 * J + 2) ∂(poissonMeasure lam) := by
        rw [integral_add (integrable_const _) (hint.const_mul _),
          integral_const_mul (CT ^ 2 * ((lam : ℝ) ^ (α - (J + 1))) ^ 2)]; simp
    _ ≤ CV * (lam : ℝ) ^ (2 * α - 1) + CT ^ 2 * ((lam : ℝ) ^ (α - (J + 1))) ^ 2 *
          ((2 * ((2 * J + 2 : ℕ) : ℝ)) ^ (2 * J + 2) * (lam : ℝ) ^ (((2 * J + 2 : ℕ) : ℝ) / 2)) := by
        gcongr
    _ ≤ CV * (lam : ℝ) ^ (2 * α - 1) + CT ^ 2 *
          (2 * ((2 * J + 2 : ℕ) : ℝ)) ^ (2 * J + 2) * (lam : ℝ) ^ (2 * α - 1) := by
        have hp : ((lam : ℝ) ^ (α - (J + 1))) ^ 2 * (lam : ℝ) ^ (((2 * J + 2 : ℕ) : ℝ) / 2) ≤
            (lam : ℝ) ^ (2 * α - 1) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le, ← Real.rpow_add hl0]
          apply Real.rpow_le_rpow_of_exponent_le hl1; push_cast; linarith
        have : 0 ≤ CT ^ 2 * (2 * ((2 * J + 2 : ℕ) : ℝ)) ^ (2 * J + 2) := by positivity
        nlinarith
    _ = C21 α * (lam : ℝ) ^ (2 * α - 1) := by
        rw [C21, hCV, hCT]; ring
end CBV
namespace CBV
open WangRenyiEntropy.Noninteger MeasureTheory ProbabilityTheory Real
open scoped NNReal Nat
lemma integrable_poly_t (lam : ℝ≥0) (q : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun y : ℕ => (1 + (y : ℝ)) ^ q * t ^ y) (poissonMeasure lam) := by
  refine integrable_po_of_le lam _ (q ! * exp 1) (exp 1 * t) fun y => ?_
  have h := one_add_pow_le_exp (y : ℝ) (by positivity) q
  rw [Real.rpow_natCast] at h
  rw [abs_of_nonneg (by positivity), mul_pow]
  calc (1 + (y : ℝ)) ^ q * t ^ y ≤ (q ! * exp 1) * exp 1 ^ y * t ^ y := by gcongr
    _ = _ := by ring
lemma integral_poly_t (lam : ℝ≥0) (q : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∫ y, (1 + (y : ℝ)) ^ q * t ^ y ∂(poissonMeasure lam) ≤
      exp ((t - 1) * lam) * (q + t * lam) ^ q := by
  set μ : ℝ≥0 := Real.toNNReal (t * lam) with hμ
  have hμc : (μ : ℝ) = t * lam := Real.coe_toNNReal _ (by positivity)
  have hpw : ∀ y : ℕ, pw lam y * ((1 + (y : ℝ)) ^ q * t ^ y) =
      exp ((t - 1) * lam) * (pw μ y * (1 + (y : ℝ)) ^ q) := by
    intro y
    unfold pw
    rw [hμc, mul_pow]
    have : exp (-(lam : ℝ)) = exp ((t - 1) * lam) * exp (-(t * lam)) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  rw [integral_po]
  simp_rw [hpw]
  rw [tsum_mul_left, ← integral_po]
  gcongr
  calc ∫ y, (1 + (y : ℝ)) ^ q ∂(poissonMeasure μ) ≤ (q + (μ : ℝ)) ^ q := integral_one_add_pow μ q
    _ = (q + t * lam) ^ q := by rw [hμc]
noncomputable def ind22 (lam : ℝ) (d y : ℕ) : ℝ :=
  if 10 * logScale d < (y : ℝ) ∧ lam / 2 < |(y : ℝ) - lam| then 1 else 0
lemma ind22_nonneg (lam : ℝ) (d y : ℕ) : 0 ≤ ind22 lam d y := by
  unfold ind22; split_ifs <;> norm_num
lemma ind22_le_one (lam : ℝ) (d y : ℕ) : ind22 lam d y ≤ 1 := by
  unfold ind22; split_ifs <;> norm_num
theorem far_core {d : ℕ} (hd : 1 ≤ d) (lam : ℝ≥0) (q : ℕ) :
    ∫ y, ind22 lam d y * (1 + (y : ℝ)) ^ q ∂(poissonMeasure lam) ≤
      2 * (q + 2 * (lam : ℝ)) ^ q * exp (-(lam : ℝ) / 40 - logScale d / 6) := by
  have hL := logScale_ge_one hd
  set L := logScale d with hLdef
  have hl0 : (0 : ℝ) ≤ lam := lam.2
  set a := max (10 * L) (3 * (lam : ℝ) / 2) with ha
  set t1 : ℝ := 6 / 5
  set t2 : ℝ := 1 / 2
  have ha0 : 0 < a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hta : 0 < t1 ^ a := Real.rpow_pos_of_pos (by norm_num) a
  have htb : 0 < t2 ^ ((lam : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
  set e2 : ℝ := if 20 * L < (lam : ℝ) then 1 else 0 with he2
  have he20 : 0 ≤ e2 := by rw [he2]; split_ifs <;> norm_num
  have hpt : ∀ y : ℕ, ind22 lam d y * (1 + (y : ℝ)) ^ q ≤
      (1 / t1 ^ a) * ((1 + (y : ℝ)) ^ q * t1 ^ y) +
        e2 * (1 / t2 ^ ((lam : ℝ) / 2)) * ((1 + (y : ℝ)) ^ q * t2 ^ y) := by
    intro y
    have hp : 0 ≤ (1 + (y : ℝ)) ^ q := by positivity
    unfold ind22
    split_ifs with h
    · rw [one_mul]
      rcases lt_abs.mp h.2 with h2 | h2
      · 
        have hya : a ≤ y := max_le h.1.le (by linarith)
        have h1 : 1 ≤ (1 / t1 ^ a) * t1 ^ y := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hta, one_mul, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hya
        have h3 : 0 ≤ e2 * (1 / t2 ^ ((lam : ℝ) / 2)) * ((1 + (y : ℝ)) ^ q * t2 ^ y) := by positivity
        nlinarith
      · 
        have hy2 : (y : ℝ) ≤ lam / 2 := by linarith
        have hlL : 20 * L < (lam : ℝ) := by linarith [h.1]
        have he : e2 = 1 := by rw [he2, if_pos hlL]
        have h1 : 1 ≤ (1 / t2 ^ ((lam : ℝ) / 2)) * t2 ^ y := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ htb, one_mul, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hy2
        have h3 : 0 ≤ (1 / t1 ^ a) * ((1 + (y : ℝ)) ^ q * t1 ^ y) := by positivity
        rw [he, one_mul]
        nlinarith
    · rw [zero_mul]; positivity
  have hI1 := integrable_poly_t lam q t1 (by norm_num)
  have hI2 := integrable_poly_t lam q t2 (by norm_num)
  have hint : Integrable (fun y : ℕ => (1 / t1 ^ a) * ((1 + (y : ℝ)) ^ q * t1 ^ y) +
      e2 * (1 / t2 ^ ((lam : ℝ) / 2)) * ((1 + (y : ℝ)) ^ q * t2 ^ y)) (poissonMeasure lam) :=
    (hI1.const_mul _).add (hI2.const_mul _)
  have hlog1 : (1 : ℝ) / 6 ≤ Real.log t1 := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 6 / 5 by norm_num)
    calc (1 : ℝ) / 6 = 1 - (6 / 5)⁻¹ := by norm_num
      _ ≤ _ := this
  have hb1 : (1 / t1 ^ a) * (exp ((t1 - 1) * lam) * (q + t1 * lam) ^ q) ≤
      (q + 2 * (lam : ℝ)) ^ q * exp (-(lam : ℝ) / 40 - L / 6) := by
    have hpq : ((q : ℝ) + t1 * lam) ^ q ≤ (q + 2 * (lam : ℝ)) ^ q := by
      gcongr; (try norm_num [t1]); (try linarith)
    have hex : (1 / t1 ^ a) * exp ((t1 - 1) * lam) ≤ exp (-(lam : ℝ) / 40 - L / 6) := by
      rw [Real.rpow_def_of_pos (by norm_num), one_div, ← Real.exp_neg, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : 10 * L ≤ a := le_max_left _ _
      have h2 : 3 * (lam : ℝ) / 2 ≤ a := le_max_right _ _
      have : a / 6 ≤ Real.log t1 * a := by nlinarith
      norm_num [t1] at *
      nlinarith
    calc (1 / t1 ^ a) * (exp ((t1 - 1) * lam) * (q + t1 * lam) ^ q)
        = ((1 / t1 ^ a) * exp ((t1 - 1) * lam)) * (q + t1 * lam) ^ q := by ring
      _ ≤ exp (-(lam : ℝ) / 40 - L / 6) * (q + 2 * (lam : ℝ)) ^ q := by gcongr
      _ = _ := by ring
  have hb2 : e2 * (1 / t2 ^ ((lam : ℝ) / 2)) * (exp ((t2 - 1) * lam) * (q + t2 * lam) ^ q) ≤
      (q + 2 * (lam : ℝ)) ^ q * exp (-(lam : ℝ) / 40 - L / 6) := by
    rw [he2]
    split_ifs with hlL
    · rw [one_mul]
      have hpq : ((q : ℝ) + t2 * lam) ^ q ≤ (q + 2 * (lam : ℝ)) ^ q := by
        gcongr; (try norm_num [t2]); (try linarith)
      have hex : (1 / t2 ^ ((lam : ℝ) / 2)) * exp ((t2 - 1) * lam) ≤
          exp (-(lam : ℝ) / 40 - L / 6) := by
        rw [Real.rpow_def_of_pos (by norm_num), one_div, ← Real.exp_neg, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hl2 : Real.log t2 = -Real.log 2 := by simp only [t2]; rw [one_div, Real.log_inv]
        rw [hl2]
        have := Real.log_two_lt_d9
        norm_num [t2]
        nlinarith
      calc (1 / t2 ^ ((lam : ℝ) / 2)) * (exp ((t2 - 1) * lam) * (q + t2 * lam) ^ q)
          = ((1 / t2 ^ ((lam : ℝ) / 2)) * exp ((t2 - 1) * lam)) * (q + t2 * lam) ^ q := by ring
        _ ≤ exp (-(lam : ℝ) / 40 - L / 6) * (q + 2 * (lam : ℝ)) ^ q := by gcongr
        _ = _ := by ring
    · rw [zero_mul, zero_mul]; positivity
  calc ∫ y, ind22 lam d y * (1 + (y : ℝ)) ^ q ∂(poissonMeasure lam)
      ≤ ∫ y, ((1 / t1 ^ a) * ((1 + (y : ℝ)) ^ q * t1 ^ y) +
        e2 * (1 / t2 ^ ((lam : ℝ) / 2)) * ((1 + (y : ℝ)) ^ q * t2 ^ y)) ∂(poissonMeasure lam) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
          mul_nonneg (ind22_nonneg _ _ _) (by positivity)) hint (Filter.Eventually.of_forall hpt)
    _ = (1 / t1 ^ a) * ∫ y, (1 + (y : ℝ)) ^ q * t1 ^ y ∂(poissonMeasure lam) +
        e2 * (1 / t2 ^ ((lam : ℝ) / 2)) * ∫ y, (1 + (y : ℝ)) ^ q * t2 ^ y ∂(poissonMeasure lam) := by
        rw [integral_add (hI1.const_mul _) (hI2.const_mul _), integral_const_mul, integral_const_mul]
    _ ≤ (1 / t1 ^ a) * (exp ((t1 - 1) * lam) * (q + t1 * lam) ^ q) +
        e2 * (1 / t2 ^ ((lam : ℝ) / 2)) * (exp ((t2 - 1) * lam) * (q + t2 * lam) ^ q) := by
        gcongr
        · exact integral_poly_t lam q t1 (by norm_num)
        · exact integral_poly_t lam q t2 (by norm_num)
    _ ≤ _ := by linarith
lemma poly_exp (b x s : ℝ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hs : 0 < s) (k : ℕ) :
    (b + x) ^ k * exp (-(x / s)) ≤ s ^ k * k ! * exp (b / s) := by
  have h := pow_mul_exp_neg_le ((b + x) / s) (by positivity) k
  rw [div_pow] at h
  have hsk : 0 < s ^ k := by positivity
  have e : exp (-(x / s)) = exp (-((b + x) / s)) * exp (b / s) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [e]
  have h2 : (b + x) ^ k * exp (-((b + x) / s)) ≤ s ^ k * k ! := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hsk] at h; linarith
  calc (b + x) ^ k * (exp (-((b + x) / s)) * exp (b / s))
      = ((b + x) ^ k * exp (-((b + x) / s))) * exp (b / s) := by ring
    _ ≤ s ^ k * k ! * exp (b / s) := by gcongr
lemma lam_rpow_le {α : ℝ} (hα : 0 < α) (lam : ℝ) (hl : 0 ≤ lam) :
    lam ^ α ≤ (1 + lam) ^ taylorDegree α := by
  have hJ := taylorDegree_ge α
  calc lam ^ α ≤ (1 + lam) ^ α := Real.rpow_le_rpow hl (by linarith) hα.le
    _ ≤ (1 + lam) ^ taylorDegree α := rpow_le_pow_of_le (by linarith) (by linarith)
lemma Hfun_abs {α : ℝ} (hα : 0 < α) (x y : ℕ) :
    |Hfun α x y| ≤ ((taylorDegree α + 1 : ℕ) : ℝ) * Bc α * (1 + (y : ℝ)) ^ taylorDegree α *
      (1 + (x : ℝ)) ^ taylorDegree α := by
  unfold Hfun
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ r ∈ Finset.range (taylorDegree α + 1), |acoef α y r * falling x r| ≤
      Bc α * (1 + (y : ℝ)) ^ taylorDegree α * (1 + (x : ℝ)) ^ taylorDegree α := by
    intro r hr
    have hr' : r ≤ taylorDegree α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [abs_mul, abs_of_nonneg (falling_nat_nonneg x r)]
    have hf : falling (x : ℝ) r ≤ (1 + (x : ℝ)) ^ taylorDegree α :=
      (falling_nat_le_pow x r).trans ((pow_le_pow_left₀ (by positivity) (by linarith) r).trans
        (pow_le_pow_right₀ (by linarith [(x.cast_nonneg : (0:ℝ) ≤ x)]) hr'))
    have := acoef_crude hα y r
    exact mul_le_mul this hf (falling_nat_nonneg x r) (mul_nonneg (Bc_nonneg α) (by positivity))
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
lemma mval_abs {α : ℝ} (hα : 0 < α) (lam : ℝ) (hl : 0 ≤ lam) (y : ℕ) :
    |mval α lam y| ≤ ((taylorDegree α + 1 : ℕ) : ℝ) * Bc α * (1 + (y : ℝ)) ^ taylorDegree α *
      (1 + lam) ^ taylorDegree α := by
  unfold mval
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ r ∈ Finset.range (taylorDegree α + 1), |acoef α y r * lam ^ r| ≤
      Bc α * (1 + (y : ℝ)) ^ taylorDegree α * (1 + lam) ^ taylorDegree α := by
    intro r hr
    have hr' : r ≤ taylorDegree α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ lam ^ r)]
    have hf : lam ^ r ≤ (1 + lam) ^ taylorDegree α :=
      (pow_le_pow_left₀ hl (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr')
    have := acoef_crude hα y r
    exact mul_le_mul this hf (by positivity) (mul_nonneg (Bc_nonneg α) (by positivity))
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
noncomputable def Cb22 (α : ℝ) : ℝ :=
  2 * (((taylorDegree α + 1 : ℕ) : ℝ) * Bc α + 1) *
    (80 ^ (2 * taylorDegree α) * ((2 * taylorDegree α) ! : ℝ) * exp (taylorDegree α / 80)) *
    (6 ^ taylorDegree α * ((taylorDegree α)! : ℝ))
theorem bias22 {α : ℝ} (hα : 0 < α) {d : ℕ} (hd : 1 ≤ d) (lam : ℝ≥0) :
    (∫ y, ind22 lam d y * |mval α lam y - (lam : ℝ) ^ α| ∂(poissonMeasure lam)) *
        (logScale d) ^ α ≤ Cb22 α := by
  have hJ := taylorDegree_ge α
  set J := taylorDegree α with hJdef
  have hL := logScale_ge_one hd
  set L := logScale d with hLdef
  have hl0 : (0 : ℝ) ≤ lam := lam.2
  set B := ((J + 1 : ℕ) : ℝ) * Bc α + 1 with hB
  have hB0 : 0 ≤ B := by have := Bc_nonneg α; positivity
  have hpt : ∀ y : ℕ, ind22 lam d y * |mval α lam y - (lam : ℝ) ^ α| ≤
      (B * (1 + (lam : ℝ)) ^ J) * (ind22 lam d y * (1 + (y : ℝ)) ^ J) := by
    intro y
    have h1 := mval_abs hα lam hl0 y
    have h2 := lam_rpow_le hα lam hl0
    rw [← hJdef] at h1 h2
    have h3 : |mval α lam y - (lam : ℝ) ^ α| ≤ B * (1 + (lam : ℝ)) ^ J * (1 + (y : ℝ)) ^ J := by
      have hy1 : (1 : ℝ) ≤ (1 + (y : ℝ)) ^ J := one_le_pow₀ (by linarith [(y.cast_nonneg : (0:ℝ) ≤ y)])
      have hl1 : (0 : ℝ) ≤ (1 + (lam : ℝ)) ^ J := by positivity
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ (lam : ℝ) ^ α), hB]
      nlinarith
    have := ind22_nonneg lam d y
    calc ind22 lam d y * |mval α lam y - (lam : ℝ) ^ α|
        ≤ ind22 lam d y * (B * (1 + (lam : ℝ)) ^ J * (1 + (y : ℝ)) ^ J) := by gcongr
      _ = _ := by ring
  have hint : Integrable (fun y : ℕ => ind22 lam d y * (1 + (y : ℝ)) ^ J) (poissonMeasure lam) :=
    integrable_po_of_poly lam _ 1 J fun y => by
      rw [one_mul, abs_of_nonneg (mul_nonneg (ind22_nonneg _ _ _) (by positivity))]
      have := ind22_le_one lam d y
      have : (0 : ℝ) ≤ (1 + (y : ℝ)) ^ J := by positivity
      nlinarith
  have hfc := far_core hd lam J
  rw [← hLdef] at hfc
  have hI : ∫ y, ind22 lam d y * |mval α lam y - (lam : ℝ) ^ α| ∂(poissonMeasure lam) ≤
      (B * (1 + (lam : ℝ)) ^ J) * (2 * (J + 2 * (lam : ℝ)) ^ J * exp (-(lam : ℝ) / 40 - L / 6)) := by
    calc ∫ y, ind22 lam d y * |mval α lam y - (lam : ℝ) ^ α| ∂(poissonMeasure lam)
        ≤ ∫ y, (B * (1 + (lam : ℝ)) ^ J) * (ind22 lam d y * (1 + (y : ℝ)) ^ J) ∂(poissonMeasure lam) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
            mul_nonneg (ind22_nonneg _ _ _) (abs_nonneg _)) (hint.const_mul _)
            (Filter.Eventually.of_forall hpt)
      _ = (B * (1 + (lam : ℝ)) ^ J) * ∫ y, ind22 lam d y * (1 + (y : ℝ)) ^ J ∂(poissonMeasure lam) :=
          integral_const_mul _ _
      _ ≤ _ := by gcongr
  have hpoly : (1 + (lam : ℝ)) ^ J * (J + 2 * (lam : ℝ)) ^ J ≤ (J + 2 * (lam : ℝ)) ^ (2 * J) := by
    rw [show 2 * J = J + J by ring, pow_add]
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    gcongr; linarith
  have hpe : (J + 2 * (lam : ℝ)) ^ (2 * J) * exp (-(lam : ℝ) / 40) ≤
      80 ^ (2 * J) * ((2 * J) ! : ℝ) * exp (J / 80) := by
    have := poly_exp J (2 * lam) 80 (by positivity) (by positivity) (by norm_num) (2 * J)
    convert this using 3; ring_nf
  have hLe : L ^ α * exp (-L / 6) ≤ 6 ^ J * (J ! : ℝ) := by
    have h1 : L ^ α ≤ L ^ J := rpow_le_pow_of_le hL (by linarith)
    have := poly_exp 0 L 6 le_rfl (by linarith) (by norm_num) J
    rw [zero_add, zero_div, Real.exp_zero, mul_one] at this
    calc L ^ α * exp (-L / 6) ≤ L ^ J * exp (-(L / 6)) := by rw [neg_div]; gcongr
      _ ≤ _ := this
  have hsplit : exp (-(lam : ℝ) / 40 - L / 6) = exp (-(lam : ℝ) / 40) * exp (-L / 6) := by
    rw [← Real.exp_add]; ring_nf
  have hLa : 0 ≤ L ^ α := by positivity
  calc (∫ y, ind22 lam d y * |mval α lam y - (lam : ℝ) ^ α| ∂(poissonMeasure lam)) * L ^ α
      ≤ (B * (1 + (lam : ℝ)) ^ J) * (2 * (J + 2 * (lam : ℝ)) ^ J *
          exp (-(lam : ℝ) / 40 - L / 6)) * L ^ α := by gcongr
    _ = 2 * B * (((1 + (lam : ℝ)) ^ J * (J + 2 * (lam : ℝ)) ^ J) * exp (-(lam : ℝ) / 40)) *
          (L ^ α * exp (-L / 6)) := by rw [hsplit]; ring
    _ ≤ 2 * B * ((J + 2 * (lam : ℝ)) ^ (2 * J) * exp (-(lam : ℝ) / 40)) *
          (L ^ α * exp (-L / 6)) := by gcongr
    _ ≤ 2 * B * (80 ^ (2 * J) * ((2 * J) ! : ℝ) * exp (J / 80)) * (6 ^ J * (J ! : ℝ)) := by
        gcongr
    _ = Cb22 α := by rw [Cb22, hB]
lemma integrable_one_add_pow (lam : ℝ≥0) (q : ℕ) :
    Integrable (fun x : ℕ => (1 + (x : ℝ)) ^ q) (poissonMeasure lam) :=
  integrable_po_of_poly lam _ 1 q fun x => by rw [one_mul, abs_of_nonneg (by positivity)]
lemma E2_crude {α : ℝ} (hα : 0 < α) (lam : ℝ≥0) (y : ℕ) :
    E2 α lam y ≤ 2 * (((taylorDegree α + 1 : ℕ) : ℝ) * Bc α) ^ 2 * (1 + (y : ℝ)) ^ (2 * taylorDegree α) *
        (2 * taylorDegree α + (lam : ℝ)) ^ (2 * taylorDegree α) +
      2 * (1 + (lam : ℝ)) ^ (2 * taylorDegree α) := by
  set J := taylorDegree α with hJdef
  have hl0 : (0 : ℝ) ≤ lam := lam.2
  unfold E2
  rw [Real.toNNReal_coe]
  set K := ((J + 1 : ℕ) : ℝ) * Bc α * (1 + (y : ℝ)) ^ J with hK
  have hK0 : 0 ≤ K := by have := Bc_nonneg α; positivity
  have hpt : ∀ x : ℕ, (Hfun α x y - (lam : ℝ) ^ α) ^ 2 ≤
      2 * K ^ 2 * (1 + (x : ℝ)) ^ (2 * J) + 2 * (1 + (lam : ℝ)) ^ (2 * J) := by
    intro x
    have h1 := Hfun_abs hα x y
    rw [← hJdef, ← hK] at h1
    have h2 := lam_rpow_le hα lam hl0
    rw [← hJdef] at h2
    have hH : Hfun α x y ^ 2 ≤ K ^ 2 * (1 + (x : ℝ)) ^ (2 * J) := by
      rw [← sq_abs]
      calc |Hfun α x y| ^ 2 ≤ (K * (1 + (x : ℝ)) ^ J) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = K ^ 2 * (1 + (x : ℝ)) ^ (2 * J) := by ring
    have hc : ((lam : ℝ) ^ α) ^ 2 ≤ (1 + (lam : ℝ)) ^ (2 * J) := by
      rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) h2 2
    nlinarith [sq_nonneg (Hfun α x y + (lam : ℝ) ^ α)]
  have hint : Integrable (fun x : ℕ => 2 * K ^ 2 * (1 + (x : ℝ)) ^ (2 * J) +
      2 * (1 + (lam : ℝ)) ^ (2 * J)) (poissonMeasure lam) :=
    ((integrable_one_add_pow lam (2 * J)).const_mul _).add (integrable_const _)
  calc ∫ x, (Hfun α x y - (lam : ℝ) ^ α) ^ 2 ∂(poissonMeasure lam)
      ≤ ∫ x, (2 * K ^ 2 * (1 + (x : ℝ)) ^ (2 * J) + 2 * (1 + (lam : ℝ)) ^ (2 * J))
          ∂(poissonMeasure lam) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _) hint
          (Filter.Eventually.of_forall hpt)
    _ = 2 * K ^ 2 * ∫ x, (1 + (x : ℝ)) ^ (2 * J) ∂(poissonMeasure lam) +
          2 * (1 + (lam : ℝ)) ^ (2 * J) := by
        rw [integral_add ((integrable_one_add_pow lam (2 * J)).const_mul _) (integrable_const _),
          integral_const_mul]
        simp
    _ ≤ 2 * K ^ 2 * (((2 * J : ℕ) : ℝ) + (lam : ℝ)) ^ (2 * J) + 2 * (1 + (lam : ℝ)) ^ (2 * J) := by
        gcongr; exact integral_one_add_pow lam (2 * J)
    _ = _ := by rw [hK]; push_cast; ring
noncomputable def Cv22 (α : ℝ) : ℝ :=
  (4 * (((taylorDegree α + 1 : ℕ) : ℝ) * Bc α) ^ 2 + 4) *
    (80 ^ (4 * taylorDegree α) * ((4 * taylorDegree α) ! : ℝ) * exp (2 * taylorDegree α / 80))
lemma mom22_a {α : ℝ} (hα : 0 < α) {d : ℕ} (hd : 1 ≤ d) (lam : ℝ≥0) :
    ∫ y, ind22 lam d y * E2 α lam y ∂(poissonMeasure lam) ≤
      (2 * (((taylorDegree α + 1 : ℕ) : ℝ) * Bc α) ^ 2 *
          (2 * taylorDegree α + (lam : ℝ)) ^ (2 * taylorDegree α)) *
        (2 * (((2 * taylorDegree α : ℕ) : ℝ) + 2 * lam) ^ (2 * taylorDegree α) *
          exp (-(lam : ℝ) / 40 - logScale d / 6)) +
      (2 * (1 + (lam : ℝ)) ^ (2 * taylorDegree α)) *
        (2 * (((0 : ℕ) : ℝ) + 2 * lam) ^ 0 * exp (-(lam : ℝ) / 40 - logScale d / 6)) := by
  set J := taylorDegree α with hJdef
  have hl0 : (0 : ℝ) ≤ lam := lam.2
  set K0 := ((J + 1 : ℕ) : ℝ) * Bc α with hK0
  set A1 := 2 * K0 ^ 2 * (2 * J + (lam : ℝ)) ^ (2 * J) with hA1
  set A2 := 2 * (1 + (lam : ℝ)) ^ (2 * J) with hA2
  have hA10 : 0 ≤ A1 := by positivity
  have hA20 : 0 ≤ A2 := by positivity
  have hpt : ∀ y : ℕ, ind22 lam d y * E2 α lam y ≤
      A1 * (ind22 lam d y * (1 + (y : ℝ)) ^ (2 * J)) + A2 * (ind22 lam d y * (1 + (y : ℝ)) ^ 0) := by
    intro y
    have h := E2_crude hα lam y
    rw [← hJdef, ← hK0] at h
    have hi := ind22_nonneg lam d y
    calc ind22 lam d y * E2 α lam y ≤ ind22 lam d y *
        (2 * K0 ^ 2 * (1 + (y : ℝ)) ^ (2 * J) * (2 * J + (lam : ℝ)) ^ (2 * J) +
          2 * (1 + (lam : ℝ)) ^ (2 * J)) := by gcongr
      _ = _ := by rw [hA1, hA2]; ring
  have hint : ∀ q : ℕ, Integrable (fun y : ℕ => ind22 lam d y * (1 + (y : ℝ)) ^ q)
      (poissonMeasure lam) := fun q =>
    integrable_po_of_poly lam _ 1 q fun y => by
      rw [one_mul, abs_of_nonneg (mul_nonneg (ind22_nonneg _ _ _) (by positivity))]
      have := ind22_le_one lam d y
      have : (0 : ℝ) ≤ (1 + (y : ℝ)) ^ q := by positivity
      nlinarith
  have hE2nn : ∀ y, 0 ≤ E2 α lam y := fun y => integral_nonneg fun x => sq_nonneg _
  have hf1 := far_core hd lam (2 * J)
  have hf0 := far_core hd lam 0
  have hintS : Integrable (fun y : ℕ => A1 * (ind22 lam d y * (1 + (y : ℝ)) ^ (2 * J)) +
      A2 * (ind22 lam d y * (1 + (y : ℝ)) ^ 0)) (poissonMeasure lam) :=
    ((hint (2 * J)).const_mul A1).add ((hint 0).const_mul A2)
  calc ∫ y, ind22 lam d y * E2 α lam y ∂(poissonMeasure lam)
      ≤ ∫ y, (A1 * (ind22 lam d y * (1 + (y : ℝ)) ^ (2 * J)) +
          A2 * (ind22 lam d y * (1 + (y : ℝ)) ^ 0)) ∂(poissonMeasure lam) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
          mul_nonneg (ind22_nonneg _ _ _) (hE2nn y))
          hintS (Filter.Eventually.of_forall hpt)
    _ = A1 * ∫ y, ind22 lam d y * (1 + (y : ℝ)) ^ (2 * J) ∂(poissonMeasure lam) +
          A2 * ∫ y, ind22 lam d y * (1 + (y : ℝ)) ^ 0 ∂(poissonMeasure lam) := by
        rw [integral_add ((hint (2 * J)).const_mul A1) ((hint 0).const_mul A2), integral_const_mul,
          integral_const_mul]
    _ ≤ _ := by
        have h1 : A1 * ∫ y, ind22 lam d y * (1 + (y : ℝ)) ^ (2 * J) ∂(poissonMeasure lam) ≤
            A1 * (2 * (((2 * J : ℕ) : ℝ) + 2 * lam) ^ (2 * J) *
              exp (-(lam : ℝ) / 40 - logScale d / 6)) := mul_le_mul_of_nonneg_left hf1 hA10
        have h2 : A2 * ∫ y, ind22 lam d y * (1 + (y : ℝ)) ^ 0 ∂(poissonMeasure lam) ≤
            A2 * (2 * (((0 : ℕ) : ℝ) + 2 * lam) ^ 0 *
              exp (-(lam : ℝ) / 40 - logScale d / 6)) := mul_le_mul_of_nonneg_left hf0 hA20
        exact add_le_add h1 h2
lemma mom22_b (J : ℕ) (hJ1 : (1 : ℝ) ≤ J) (K0 lam L : ℝ) (hl0 : 0 ≤ lam) (hL : 0 ≤ L) :
    (2 * K0 ^ 2 * (2 * J + lam) ^ (2 * J)) *
        (2 * (((2 * J : ℕ) : ℝ) + 2 * lam) ^ (2 * J) * exp (-lam / 40 - L / 6)) +
      (2 * (1 + lam) ^ (2 * J)) * (2 * (((0 : ℕ) : ℝ) + 2 * lam) ^ 0 * exp (-lam / 40 - L / 6)) ≤
    (4 * K0 ^ 2 + 4) * (80 ^ (4 * J) * ((4 * J) ! : ℝ) * exp (2 * J / 80)) := by
  have hEle : exp (-lam / 40 - L / 6) ≤ exp (-lam / 40) := by
    apply Real.exp_le_exp.mpr; linarith
  set P := (2 * J + 2 * lam) ^ (4 * J) with hP
  have hp1 : (2 * J + lam) ^ (2 * J) * (((2 * J : ℕ) : ℝ) + 2 * lam) ^ (2 * J) ≤ P := by
    rw [hP, show 4 * J = 2 * J + 2 * J by ring, pow_add]; push_cast
    gcongr <;> linarith
  have hp2 : (1 + lam) ^ (2 * J) ≤ P := by
    calc (1 + lam) ^ (2 * J) ≤ (2 * J + 2 * lam) ^ (2 * J) := by gcongr <;> linarith
      _ ≤ P := pow_le_pow_right₀ (by linarith) (by omega)
  have hpe : P * exp (-lam / 40) ≤ 80 ^ (4 * J) * ((4 * J) ! : ℝ) * exp (2 * J / 80) := by
    have := poly_exp (2 * J) (2 * lam) 80 (by positivity) (by positivity) (by norm_num) (4 * J)
    rw [hP]; convert this using 3; ring_nf
  have hE0 : 0 ≤ exp (-lam / 40 - L / 6) := (Real.exp_pos _).le
  have hx : 0 ≤ exp (-lam / 40) := (Real.exp_pos _).le
  have hK2 : 0 ≤ K0 ^ 2 := sq_nonneg _
  simp only [pow_zero, mul_one]
  have e1 : 2 * K0 ^ 2 * (2 * J + lam) ^ (2 * J) *
      (2 * (((2 * J : ℕ) : ℝ) + 2 * lam) ^ (2 * J) * exp (-lam / 40 - L / 6)) =
      4 * K0 ^ 2 * ((2 * J + lam) ^ (2 * J) * (((2 * J : ℕ) : ℝ) + 2 * lam) ^ (2 * J)) *
        exp (-lam / 40 - L / 6) := by ring
  have e2 : 2 * (1 + lam) ^ (2 * J) * (2 * exp (-lam / 40 - L / 6)) =
      4 * (1 + lam) ^ (2 * J) * exp (-lam / 40 - L / 6) := by ring
  rw [e1, e2]
  have i1 : 4 * K0 ^ 2 * ((2 * J + lam) ^ (2 * J) * (((2 * J : ℕ) : ℝ) + 2 * lam) ^ (2 * J)) *
      exp (-lam / 40 - L / 6) ≤ 4 * K0 ^ 2 * P * exp (-lam / 40) := by gcongr
  have i2 : 4 * (1 + lam) ^ (2 * J) * exp (-lam / 40 - L / 6) ≤ 4 * P * exp (-lam / 40) := by
    gcongr
  have i3 : (4 * K0 ^ 2 + 4) * (P * exp (-lam / 40)) ≤
      (4 * K0 ^ 2 + 4) * (80 ^ (4 * J) * ((4 * J) ! : ℝ) * exp (2 * J / 80)) := by gcongr
  nlinarith
theorem mom22 {α : ℝ} (hα : 0 < α) {d : ℕ} (hd : 1 ≤ d) (lam : ℝ≥0) :
    ∫ y, ind22 lam d y * E2 α lam y ∂(poissonMeasure lam) ≤ Cv22 α := by
  have hJ := taylorDegree_ge α
  refine (mom22_a hα hd lam).trans ?_
  rw [Cv22]
  exact mom22_b _ (by linarith) _ _ _ lam.2 (by linarith [logScale_ge_one hd])
end CBV
namespace CBV
open WangRenyiEntropy.Noninteger MeasureTheory ProbabilityTheory Real
open scoped NNReal Nat
noncomputable def W (α : ℝ) (d : ℕ) (Q : Polynomial ℝ) (xy : ℕ × ℕ) : ℝ :=
  ind1 d xy.2 * Sfun α d Q xy.1 + (1 - ind1 d xy.2) * Hfun α xy.1 xy.2
lemma Z_eq (α n : ℝ) (hn : 0 < n) {d : ℕ} (hd : 1 ≤ d) (Q : Polynomial ℝ) (xy : ℕ × ℕ) :
    coordinateEstimate α n d Q xy = n ^ (-α) * W α d Q xy := by
  unfold coordinateEstimate W ind1
  split_ifs with h
  · rw [smallEstimate_eq α n hn d hd Q]; ring
  · rw [largeEstimate_eq, Real.rpow_eq_pow]; ring
lemma integrable_prod_poly (lam : ℝ≥0) (f : ℕ × ℕ → ℝ) (A B : ℝ) (q : ℕ)
    (h : ∀ xy : ℕ × ℕ, |f xy| ≤ A + B * ((1 + (xy.1 : ℝ)) ^ q * (1 + (xy.2 : ℝ)) ^ q)) :
    Integrable f ((poissonMeasure lam).prod (poissonMeasure lam)) := by
  have hG : Integrable (fun xy : ℕ × ℕ => A + B * ((1 + (xy.1 : ℝ)) ^ q * (1 + (xy.2 : ℝ)) ^ q))
      ((poissonMeasure lam).prod (poissonMeasure lam)) :=
    (integrable_const A).add
      (((integrable_one_add_pow lam q).mul_prod (integrable_one_add_pow lam q)).const_mul B)
  refine hG.mono' (measurable_of_countable f).aestronglyMeasurable (ae_of_all _ fun xy => ?_)
  rw [Real.norm_eq_abs]; exact h xy
lemma ind1_cases (d y : ℕ) : ind1 d y = 0 ∨ ind1 d y = 1 := by
  unfold ind1; split_ifs <;> simp
lemma ind2_split (lam : ℝ) (d y : ℕ) : 1 - ind1 d y = ind21 lam d y + ind22 lam d y := by
  unfold ind1 ind21 ind22
  by_cases h : (y : ℝ) ≤ 10 * logScale d
  · rw [if_pos h, if_neg (fun h' => absurd h'.1 (not_lt.mpr h)),
      if_neg (fun h' => absurd h'.1 (not_lt.mpr h))]; norm_num
  · push Not at h
    rw [if_neg (not_le.mpr h)]
    by_cases h2 : |(y : ℝ) - lam| ≤ lam / 2
    · rw [if_pos ⟨h, h2⟩, if_neg (fun h' => absurd h'.2 (not_lt.mpr h2))]; norm_num
    · rw [if_neg (fun h' => h2 h'.2), if_pos ⟨h, not_le.mp h2⟩]; norm_num
lemma ind1_le_one (d y : ℕ) : ind1 d y ≤ 1 := by unfold ind1; split_ifs <;> norm_num
lemma ind1_nonneg' (d y : ℕ) : 0 ≤ ind1 d y := by unfold ind1; split_ifs <;> norm_num
lemma inner_H (α : ℝ) (lam : ℝ≥0) (y : ℕ) (g c : ℝ) :
    ∫ x, g * (Hfun α x y - c) ∂(poissonMeasure lam) = g * (mval α lam y - c) := by
  rw [integral_const_mul, integral_sub (by simp_rw [Hfun_eq_Gp]; exact integrable_Gp lam _ _)
    (integrable_const c)]
  simp_rw [Hfun_eq_Gp]
  rw [integral_Gp]; simp [mval]
lemma inner_H2 (α : ℝ) (lam : ℝ≥0) (y : ℕ) (g : ℝ) :
    ∫ x, g * (Hfun α x y - (lam : ℝ) ^ α) ^ 2 ∂(poissonMeasure lam) = g * E2 α lam y := by
  rw [integral_const_mul]; unfold E2; rw [Real.toNNReal_coe]
lemma large_bias_eq {α : ℝ} (hα : 0 < α) (d : ℕ) (lam : ℝ≥0) (c : ℝ) :
    ∫ xy, (1 - ind1 d xy.2) * (Hfun α xy.1 xy.2 - c) ∂((poissonMeasure lam).prod (poissonMeasure lam)) =
      ∫ y, (1 - ind1 d y) * (mval α lam y - c) ∂(poissonMeasure lam) := by
  set K := ((taylorDegree α + 1 : ℕ) : ℝ) * Bc α
  have hint : Integrable (fun xy : ℕ × ℕ => (1 - ind1 d xy.2) * (Hfun α xy.1 xy.2 - c))
      ((poissonMeasure lam).prod (poissonMeasure lam)) := by
    refine integrable_prod_poly lam _ |c| K (taylorDegree α) fun xy => ?_
    have h1 := Hfun_abs hα xy.1 xy.2
    have h0 := ind1_nonneg' d xy.2
    have h1' := ind1_le_one d xy.2
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ind1 d xy.2)]
    have : |Hfun α xy.1 xy.2 - c| ≤ |c| + K * ((1 + (xy.1 : ℝ)) ^ taylorDegree α *
        (1 + (xy.2 : ℝ)) ^ taylorDegree α) := by
      refine (abs_sub _ _).trans ?_; linarith
    have h2 : 0 ≤ |Hfun α xy.1 xy.2 - c| := abs_nonneg _
    nlinarith
  rw [integral_prod_symm _ hint]
  exact integral_congr_ae (ae_of_all _ fun y => inner_H α lam y (1 - ind1 d y) c)
lemma large_mom_eq {α : ℝ} (hα : 0 < α) (d : ℕ) (lam : ℝ≥0) :
    ∫ xy, (1 - ind1 d xy.2) * (Hfun α xy.1 xy.2 - (lam : ℝ) ^ α) ^ 2
        ∂((poissonMeasure lam).prod (poissonMeasure lam)) =
      ∫ y, (1 - ind1 d y) * E2 α lam y ∂(poissonMeasure lam) := by
  set K := ((taylorDegree α + 1 : ℕ) : ℝ) * Bc α
  set J := taylorDegree α with hJ
  have hint : Integrable (fun xy : ℕ × ℕ => (1 - ind1 d xy.2) * (Hfun α xy.1 xy.2 - (lam : ℝ) ^ α) ^ 2)
      ((poissonMeasure lam).prod (poissonMeasure lam)) := by
    refine integrable_prod_poly lam _ (2 * ((lam : ℝ) ^ α) ^ 2) (2 * K ^ 2) (2 * J) fun xy => ?_
    have h1 := Hfun_abs hα xy.1 xy.2
    rw [← hJ] at h1
    have h0 := ind1_nonneg' d xy.2
    have h1' := ind1_le_one d xy.2
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ind1 d xy.2), abs_of_nonneg (sq_nonneg _)]
    have hH : Hfun α xy.1 xy.2 ^ 2 ≤ K ^ 2 * ((1 + (xy.1 : ℝ)) ^ (2 * J) * (1 + (xy.2 : ℝ)) ^ (2 * J)) := by
      rw [← sq_abs]
      calc |Hfun α xy.1 xy.2| ^ 2 ≤ (K * (1 + (xy.2 : ℝ)) ^ J * (1 + (xy.1 : ℝ)) ^ J) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = _ := by ring
    have : (Hfun α xy.1 xy.2 - (lam : ℝ) ^ α) ^ 2 ≤ 2 * ((lam : ℝ) ^ α) ^ 2 +
        2 * K ^ 2 * ((1 + (xy.1 : ℝ)) ^ (2 * J) * (1 + (xy.2 : ℝ)) ^ (2 * J)) := by
      nlinarith [sq_nonneg (Hfun α xy.1 xy.2 + (lam : ℝ) ^ α)]
    have h2 : 0 ≤ (Hfun α xy.1 xy.2 - (lam : ℝ) ^ α) ^ 2 := sq_nonneg _
    nlinarith
  rw [integral_prod_symm _ hint]
  exact integral_congr_ae (ae_of_all _ fun y => inner_H2 α lam y (1 - ind1 d y))
lemma ind21_le_one (lam : ℝ) (d y : ℕ) : ind21 lam d y ≤ 1 := by
  unfold ind21; split_ifs <;> norm_num
lemma large_bias_bound {α : ℝ} (hα : 0 < α) {d : ℕ} (hd : 1 ≤ d) (lam : ℝ≥0) :
    |∫ y, (1 - ind1 d y) * (mval α lam y - (lam : ℝ) ^ α) ∂(poissonMeasure lam)| ≤
      (∫ y, ind21 lam d y * |mval α lam y - (lam : ℝ) ^ α| ∂(poissonMeasure lam)) +
      ∫ y, ind22 lam d y * |mval α lam y - (lam : ℝ) ^ α| ∂(poissonMeasure lam) := by
  set J := taylorDegree α with hJ
  have hl0 : (0 : ℝ) ≤ lam := lam.2
  set B := ((J + 1 : ℕ) : ℝ) * Bc α * (1 + (lam : ℝ)) ^ J + (lam : ℝ) ^ α with hB
  have hmb : ∀ y : ℕ, |mval α lam y - (lam : ℝ) ^ α| ≤ B * (1 + (y : ℝ)) ^ J := by
    intro y
    have h1 := mval_abs hα lam hl0 y
    rw [← hJ] at h1
    have hy1 : (1 : ℝ) ≤ (1 + (y : ℝ)) ^ J := one_le_pow₀ (by linarith [(y.cast_nonneg : (0:ℝ) ≤ y)])
    have hla : 0 ≤ (lam : ℝ) ^ α := by positivity
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hla, hB]
    nlinarith
  have hI : ∀ (g : ℕ → ℝ), (∀ y, 0 ≤ g y) → (∀ y, g y ≤ 1) →
      Integrable (fun y => g y * (mval α lam y - (lam : ℝ) ^ α)) (poissonMeasure lam) := by
    intro g h0 h1
    refine integrable_po_of_poly lam _ B J fun y => ?_
    rw [abs_mul, abs_of_nonneg (h0 y)]
    have := hmb y
    have := h1 y
    have := h0 y
    nlinarith [abs_nonneg (mval α lam y - (lam : ℝ) ^ α)]
  have hsplit : (fun y => (1 - ind1 d y) * (mval α lam y - (lam : ℝ) ^ α)) =
      fun y => ind21 lam d y * (mval α lam y - (lam : ℝ) ^ α) +
        ind22 lam d y * (mval α lam y - (lam : ℝ) ^ α) := by
    funext y; rw [ind2_split (lam : ℝ) d y]; ring
  have i21 := hI (ind21 lam d) (ind21_nonneg (lam : ℝ) d) (ind21_le_one (lam : ℝ) d)
  have i22 := hI (ind22 lam d) (ind22_nonneg (lam : ℝ) d) (ind22_le_one (lam : ℝ) d)
  rw [hsplit, integral_add i21 i22]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_integral_le_integral_abs).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => ?_)))
    simp only [abs_mul, abs_of_nonneg (ind21_nonneg _ _ y)]
  · refine (abs_integral_le_integral_abs).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun y => ?_)))
    simp only [abs_mul, abs_of_nonneg (ind22_nonneg _ _ y)]
lemma large_mom_split {α : ℝ} (hα : 0 < α) (d : ℕ) (lam : ℝ≥0) :
    ∫ y, (1 - ind1 d y) * E2 α lam y ∂(poissonMeasure lam) =
      (∫ y, ind21 lam d y * E2 α lam y ∂(poissonMeasure lam)) +
      ∫ y, ind22 lam d y * E2 α lam y ∂(poissonMeasure lam) := by
  set J := taylorDegree α with hJ
  set B := 2 * (((J + 1 : ℕ) : ℝ) * Bc α) ^ 2 * (2 * J + (lam : ℝ)) ^ (2 * J) +
    2 * (1 + (lam : ℝ)) ^ (2 * J) with hB
  have hE : ∀ y : ℕ, 0 ≤ E2 α lam y ∧ E2 α lam y ≤ B * (1 + (y : ℝ)) ^ (2 * J) := by
    intro y
    refine ⟨integral_nonneg fun x => sq_nonneg _, ?_⟩
    have h := E2_crude hα lam y
    rw [← hJ] at h
    have hy1 : (1 : ℝ) ≤ (1 + (y : ℝ)) ^ (2 * J) := one_le_pow₀ (by linarith [(y.cast_nonneg : (0:ℝ) ≤ y)])
    have : 0 ≤ 2 * (1 + (lam : ℝ)) ^ (2 * J) := by positivity
    rw [hB]; nlinarith
  have hI : ∀ (g : ℕ → ℝ), (∀ y, 0 ≤ g y) → (∀ y, g y ≤ 1) →
      Integrable (fun y => g y * E2 α lam y) (poissonMeasure lam) := by
    intro g h0 h1
    refine integrable_po_of_poly lam _ B (2 * J) fun y => ?_
    rw [abs_mul, abs_of_nonneg (h0 y), abs_of_nonneg (hE y).1]
    have := (hE y).2
    have := h1 y
    have := h0 y
    nlinarith [(hE y).1]
  have hsplit : (fun y => (1 - ind1 d y) * E2 α lam y) =
      fun y => ind21 lam d y * E2 α lam y + ind22 lam d y * E2 α lam y := by
    funext y; rw [ind2_split (lam : ℝ) d y]; ring
  rw [hsplit, integral_add (hI (ind21 lam d) (ind21_nonneg (lam : ℝ) d) (ind21_le_one (lam : ℝ) d))
    (hI (ind22 lam d) (ind22_nonneg (lam : ℝ) d) (ind22_le_one (lam : ℝ) d))]
section Total
variable {α c : ℝ} (hα : NonintegerOrder α) (hc : ApproximationConstant α c)
  {d : ℕ} (hd : 1 ≤ d) (Q : Polynomial ℝ) (hQ : IsBestApproximation α (approximationDegree d) Q)
  (lam : ℝ≥0)
include hα hc hd hQ
lemma W_sq_bound (xy : ℕ × ℕ) :
    |W α d Q xy| ≤ c * (40 * logScale d) ^ α * 16 ^ approximationDegree d +
      ((taylorDegree α + 1 : ℕ) : ℝ) * Bc α * ((1 + (xy.1 : ℝ)) ^ taylorDegree α *
        (1 + (xy.2 : ℝ)) ^ taylorDegree α) := by
  have h1 := Sfun_bound hc hd Q hQ xy.1
  have h2 := Hfun_abs hα.1 xy.1 xy.2
  have h0 := ind1_nonneg' d xy.2
  have h1' := ind1_le_one d xy.2
  unfold W
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by linarith : 0 ≤ 1 - ind1 d xy.2)]
  have := abs_nonneg (Sfun α d Q xy.1)
  have := abs_nonneg (Hfun α xy.1 xy.2)
  have e : ((taylorDegree α + 1 : ℕ) : ℝ) * Bc α * ((1 + (xy.1 : ℝ)) ^ taylorDegree α *
        (1 + (xy.2 : ℝ)) ^ taylorDegree α) = ((taylorDegree α + 1 : ℕ) : ℝ) * Bc α *
        (1 + (xy.2 : ℝ)) ^ taylorDegree α * (1 + (xy.1 : ℝ)) ^ taylorDegree α := by ring
  rw [e]; nlinarith
lemma integrable_W : Integrable (W α d Q) ((poissonMeasure lam).prod (poissonMeasure lam)) :=
  integrable_prod_poly lam _ _ _ _ (W_sq_bound hα hc hd Q hQ)
lemma integrable_W_sq :
    Integrable (fun xy => W α d Q xy ^ 2) ((poissonMeasure lam).prod (poissonMeasure lam)) := by
  set A := c * (40 * logScale d) ^ α * 16 ^ approximationDegree d
  set K := ((taylorDegree α + 1 : ℕ) : ℝ) * Bc α
  set J := taylorDegree α
  refine integrable_prod_poly lam _ (2 * A ^ 2) (2 * K ^ 2) (2 * J) fun xy => ?_
  have h := W_sq_bound hα hc hd Q hQ xy
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have hA : 0 ≤ A := le_trans (abs_nonneg _) (Sfun_bound hc hd Q hQ 0)
  have hw := abs_nonneg (W α d Q xy)
  have hp : (1 + (xy.1 : ℝ)) ^ (2 * J) * (1 + (xy.2 : ℝ)) ^ (2 * J) =
      ((1 + (xy.1 : ℝ)) ^ J * (1 + (xy.2 : ℝ)) ^ J) ^ 2 := by ring
  rw [hp]
  nlinarith [sq_nonneg (A - K * ((1 + (xy.1 : ℝ)) ^ J * (1 + (xy.2 : ℝ)) ^ J))]
lemma bias_total :
    ∫ xy, (W α d Q xy - (lam : ℝ) ^ α) ∂((poissonMeasure lam).prod (poissonMeasure lam)) =
      (∫ y, ind1 d y ∂(poissonMeasure lam)) * ((∫ x, Sfun α d Q x ∂(poissonMeasure lam)) - (lam : ℝ) ^ α) +
      ∫ y, (1 - ind1 d y) * (mval α lam y - (lam : ℝ) ^ α) ∂(poissonMeasure lam) := by
  set cc := (lam : ℝ) ^ α
  have hdec : (fun xy : ℕ × ℕ => W α d Q xy - cc) = fun xy =>
      (Sfun α d Q xy.1 - cc) * ind1 d xy.2 + (1 - ind1 d xy.2) * (Hfun α xy.1 xy.2 - cc) := by
    funext xy; unfold W; ring
  have Bs := Sfun_bound hc hd Q hQ
  have i1 : Integrable (fun xy : ℕ × ℕ => (Sfun α d Q xy.1 - cc) * ind1 d xy.2)
      ((poissonMeasure lam).prod (poissonMeasure lam)) := by
    refine integrable_prod_poly lam _ (c * (40 * logScale d) ^ α * 16 ^ approximationDegree d + |cc|)
      0 0 fun xy => ?_
    rw [zero_mul, add_zero, abs_mul, abs_of_nonneg (ind1_nonneg' d xy.2)]
    have := ind1_le_one d xy.2
    have := ind1_nonneg' d xy.2
    have h3 : |Sfun α d Q xy.1 - cc| ≤ c * (40 * logScale d) ^ α * 16 ^ approximationDegree d + |cc| :=
      (abs_sub _ _).trans (by linarith [Bs xy.1])
    nlinarith [abs_nonneg (Sfun α d Q xy.1 - cc)]
  have i2 : Integrable (fun xy : ℕ × ℕ => (1 - ind1 d xy.2) * (Hfun α xy.1 xy.2 - cc))
      ((poissonMeasure lam).prod (poissonMeasure lam)) := by
    have hi := (integrable_W hα hc hd Q hQ lam).sub (integrable_const cc)
    have : (fun xy : ℕ × ℕ => (1 - ind1 d xy.2) * (Hfun α xy.1 xy.2 - cc)) =
        fun xy => (W α d Q xy - cc) - (Sfun α d Q xy.1 - cc) * ind1 d xy.2 := by
      funext xy; unfold W; ring
    rw [this]; exact hi.sub i1
  rw [hdec, integral_add i1 i2, integral_prod_mul (fun x => Sfun α d Q x - cc) (fun y => ind1 d y),
    large_bias_eq hα.1 d lam cc, integral_sub (integrable_Sfun lam hc hd Q hQ) (integrable_const cc)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring
lemma mom_total :
    ∫ xy, (W α d Q xy - (lam : ℝ) ^ α) ^ 2 ∂((poissonMeasure lam).prod (poissonMeasure lam)) =
      (∫ y, ind1 d y ∂(poissonMeasure lam)) * ∫ x, (Sfun α d Q x - (lam : ℝ) ^ α) ^ 2 ∂(poissonMeasure lam) +
      ∫ y, (1 - ind1 d y) * E2 α lam y ∂(poissonMeasure lam) := by
  set cc := (lam : ℝ) ^ α
  have hdec : (fun xy : ℕ × ℕ => (W α d Q xy - cc) ^ 2) = fun xy =>
      (Sfun α d Q xy.1 - cc) ^ 2 * ind1 d xy.2 + (1 - ind1 d xy.2) * (Hfun α xy.1 xy.2 - cc) ^ 2 := by
    funext xy; unfold W
    rcases ind1_cases d xy.2 with h | h <;> rw [h] <;> ring
  have Bs := Sfun_bound hc hd Q hQ
  set M := (c * (40 * logScale d) ^ α * 16 ^ approximationDegree d + |cc|) ^ 2
  have i1 : Integrable (fun xy : ℕ × ℕ => (Sfun α d Q xy.1 - cc) ^ 2 * ind1 d xy.2)
      ((poissonMeasure lam).prod (poissonMeasure lam)) := by
    refine integrable_prod_poly lam _ M 0 0 fun xy => ?_
    rw [zero_mul, add_zero, abs_mul, abs_of_nonneg (ind1_nonneg' d xy.2), abs_of_nonneg (sq_nonneg _)]
    have := ind1_le_one d xy.2
    have := ind1_nonneg' d xy.2
    have h3 : |Sfun α d Q xy.1 - cc| ≤ c * (40 * logScale d) ^ α * 16 ^ approximationDegree d + |cc| :=
      (abs_sub _ _).trans (by linarith [Bs xy.1])
    have h4 : (Sfun α d Q xy.1 - cc) ^ 2 ≤ M := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    nlinarith [sq_nonneg (Sfun α d Q xy.1 - cc)]
  have i2 : Integrable (fun xy : ℕ × ℕ => (1 - ind1 d xy.2) * (Hfun α xy.1 xy.2 - cc) ^ 2)
      ((poissonMeasure lam).prod (poissonMeasure lam)) := by
    have hi : Integrable (fun xy => (W α d Q xy - cc) ^ 2)
        ((poissonMeasure lam).prod (poissonMeasure lam)) := by
      have : (fun xy => (W α d Q xy - cc) ^ 2) = fun xy => W α d Q xy ^ 2 + (-2 * cc) * W α d Q xy + cc ^ 2 := by
        funext xy; ring
      rw [this]
      exact ((integrable_W_sq hα hc hd Q hQ lam).add ((integrable_W hα hc hd Q hQ lam).const_mul _)).add
        (integrable_const _)
    have : (fun xy : ℕ × ℕ => (1 - ind1 d xy.2) * (Hfun α xy.1 xy.2 - cc) ^ 2) =
        fun xy => (W α d Q xy - cc) ^ 2 - (Sfun α d Q xy.1 - cc) ^ 2 * ind1 d xy.2 := by
      funext xy; have := congrFun hdec xy; rw [this]; ring
    rw [this]; exact hi.sub i1
  rw [hdec, integral_add i1 i2, integral_prod_mul (fun x => (Sfun α d Q x - cc) ^ 2) (fun y => ind1 d y),
    large_mom_eq hα.1 d lam]
  ring
lemma main_bias :
    |∫ xy, (W α d Q xy - (lam : ℝ) ^ α) ∂((poissonMeasure lam).prod (poissonMeasure lam))| *
        (logScale d) ^ α ≤
      c * (256 * (taylorDegree α : ℝ)) ^ (3 * taylorDegree α) +
      |falling α (taylorDegree α + 1)| * 2 ^ (taylorDegree α + 1) *
        (2 * (taylorDegree α + 1 : ℕ) : ℝ) ^ (taylorDegree α + 1) + Cb22 α := by
  rw [bias_total hα hc hd Q hQ lam]
  have h1 := small_bias hα hc hd Q hQ lam
  have h2 := large_bias_bound hα.1 hd lam
  have h3 := bias21 hα.1 hd lam
  have h4 := bias22 hα.1 hd lam
  have hLa : 0 ≤ (logScale d) ^ α := by have := logScale_ge_one hd; positivity
  calc |(∫ y, ind1 d y ∂(poissonMeasure lam)) * ((∫ x, Sfun α d Q x ∂(poissonMeasure lam)) - (lam : ℝ) ^ α) +
        ∫ y, (1 - ind1 d y) * (mval α lam y - (lam : ℝ) ^ α) ∂(poissonMeasure lam)| * (logScale d) ^ α
      ≤ (|(∫ y, ind1 d y ∂(poissonMeasure lam)) * ((∫ x, Sfun α d Q x ∂(poissonMeasure lam)) - (lam : ℝ) ^ α)| +
          ((∫ y, ind21 lam d y * |mval α lam y - (lam : ℝ) ^ α| ∂(poissonMeasure lam)) +
          ∫ y, ind22 lam d y * |mval α lam y - (lam : ℝ) ^ α| ∂(poissonMeasure lam))) * (logScale d) ^ α := by
        gcongr; exact (abs_add_le _ _).trans (add_le_add le_rfl h2)
    _ = |(∫ y, ind1 d y ∂(poissonMeasure lam)) * ((∫ x, Sfun α d Q x ∂(poissonMeasure lam)) - (lam : ℝ) ^ α)| *
          (logScale d) ^ α +
        (∫ y, ind21 lam d y * |mval α lam y - (lam : ℝ) ^ α| ∂(poissonMeasure lam)) * (logScale d) ^ α +
        (∫ y, ind22 lam d y * |mval α lam y - (lam : ℝ) ^ α| ∂(poissonMeasure lam)) * (logScale d) ^ α := by
        ring
    _ ≤ _ := by linarith
lemma main_mom :
    ∫ xy, (W α d Q xy - (lam : ℝ) ^ α) ^ 2 ∂((poissonMeasure lam).prod (poissonMeasure lam)) ≤
      c ^ 2 * (256 * (taylorDegree α : ℝ)) ^ (4 * taylorDegree α) *
        ((logScale d) ^ (2 * α) * (d : ℝ) ^ ((1 : ℝ) / 4)) +
      (∫ y, ind21 lam d y * E2 α lam y ∂(poissonMeasure lam)) + Cv22 α := by
  rw [mom_total hα hc hd Q hQ lam, large_mom_split hα.1 d lam]
  have h1 := small_mom2 hα hc hd Q hQ lam
  have h4 := mom22 hα.1 hd lam
  linarith
end Total
lemma var_le {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] (f : S → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun z => f z ^ 2) μ) (a : ℝ) :
    ∫ z, (f z - ∫ w, f w ∂μ) ^ 2 ∂μ ≤ ∫ z, (f z - a) ^ 2 ∂μ := by
  have key : ∀ b : ℝ, ∫ z, (f z - b) ^ 2 ∂μ = (∫ z, f z ^ 2 ∂μ) - 2 * b * (∫ z, f z ∂μ) + b ^ 2 := by
    intro b
    have : (fun z => (f z - b) ^ 2) = fun z => f z ^ 2 + (-2 * b) * f z + b ^ 2 := by funext z; ring
    rw [this, integral_add, integral_add, integral_const_mul]
    · simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
    · exact hf2
    · exact hf.const_mul _
    · exact hf2.add (hf.const_mul _)
    · exact integrable_const _
  rw [key, key]
  nlinarith [sq_nonneg ((∫ z, f z ∂μ) - a)]
end CBV
namespace CBV
open WangRenyiEntropy.Noninteger MeasureTheory ProbabilityTheory Real
open scoped NNReal Nat
lemma falling_abs_le {α : ℝ} (hα : 0 < α) (k : ℕ) (hk : k ≤ taylorDegree α + 1) :
    |falling α k| ≤ (2 * (taylorDegree α : ℝ)) ^ k := by
  have hJ := taylorDegree_ge α
  unfold falling
  rw [Finset.abs_prod, ← Finset.card_range k, ← Finset.prod_const]
  rw [Finset.card_range]
  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun l hl => ?_
  have hl' : (l : ℝ) ≤ taylorDegree α := by
    have := Finset.mem_range.mp hl; exact_mod_cast (by omega : l ≤ taylorDegree α)
  rw [abs_le]; constructor <;> linarith [(l.cast_nonneg : (0:ℝ) ≤ l)]
lemma Bc_le {α : ℝ} (hα : 0 < α) : Bc α ≤ (256 * (taylorDegree α : ℝ)) ^ (taylorDegree α + 1) := by
  have hJ := taylorDegree_ge α
  set J := taylorDegree α with hJdef
  have hJ1 : (1 : ℝ) ≤ J := by linarith
  have hterm : ∀ j ∈ Finset.range (J + 1), |realBinomial α j| * 2 ^ j ≤ (4 * (J : ℝ)) ^ J := by
    intro j hj
    have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : |realBinomial α j| ≤ (2 * (J : ℝ)) ^ j := by
      unfold realBinomial
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (j ! : ℝ))]
      have hf : (1 : ℝ) ≤ (j ! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
      exact (div_le_self (abs_nonneg _) hf).trans (falling_abs_le hα j (by omega))
    calc |realBinomial α j| * 2 ^ j ≤ (2 * (J : ℝ)) ^ j * 2 ^ j := by gcongr
      _ = (4 * (J : ℝ)) ^ j := by rw [← mul_pow]; ring_nf
      _ ≤ (4 * (J : ℝ)) ^ J := pow_le_pow_right₀ (by linarith) hj'
  unfold Bc
  calc ∑ j ∈ Finset.range (J + 1), |realBinomial α j| * 2 ^ j
      ≤ ∑ j ∈ Finset.range (J + 1), (4 * (J : ℝ)) ^ J := Finset.sum_le_sum hterm
    _ = ((J : ℝ) + 1) * (4 * (J : ℝ)) ^ J := by simp
    _ ≤ (4 * (J : ℝ)) * (4 * (J : ℝ)) ^ J := by gcongr; linarith
    _ = (4 * (J : ℝ)) ^ (J + 1) := by ring
    _ ≤ (256 * (J : ℝ)) ^ (J + 1) := by gcongr; linarith
lemma fact_le' (m : ℕ) : ((m ! : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
lemma exp_le_three (x : ℝ) (J : ℕ) (hx : x ≤ J) : exp x ≤ 3 ^ J := by
  calc exp x ≤ exp J := Real.exp_le_exp.mpr hx
    _ = exp 1 ^ J := by rw [← Real.exp_nat_mul, mul_one]
    _ ≤ 3 ^ J := by
        gcongr; exact (Real.exp_one_lt_d9).le.trans (by norm_num)
section Gen
variable (J : ℕ) (hJn : 4 ≤ J) (B F : ℝ) (hB0 : 0 ≤ B) (hB : B ≤ (256 * (J : ℝ)) ^ (J + 1))
  (hF0 : 0 ≤ F) (hF : F ≤ (256 * (J : ℝ)) ^ (J + 1))
include hJn hB0 hB hF0 hF
lemma gen_basic :
    ((J + 1 : ℕ) : ℝ) * B + 1 ≤ (256 * (J : ℝ)) ^ (J + 2) := by
  set T := 256 * (J : ℝ) with hT
  have hJ4 : (4 : ℝ) ≤ J := by exact_mod_cast hJn
  have hT0 : (1 : ℝ) ≤ T := by rw [hT]; linarith
  have hJ2 : 2 * ((J + 1 : ℕ) : ℝ) ≤ T := by push_cast; rw [hT]; linarith
  have h0 : (0:ℝ) ≤ T ^ (J + 1) := by positivity
  have h4 : (1 : ℝ) ≤ T ^ (J + 1) := one_le_pow₀ hT0
  have : ((J + 1 : ℕ) : ℝ) * B ≤ ((J + 1 : ℕ) : ℝ) * T ^ (J + 1) := by gcongr
  have h2 : T * T ^ (J + 1) = T ^ (J + 2) := by ring
  rw [← h2]; nlinarith
lemma gen_bias :
    F * 2 ^ (J + 1) * (2 * (J + 1 : ℕ) : ℝ) ^ (J + 1) +
      2 * (((J + 1 : ℕ) : ℝ) * B + 1) *
        ((80 : ℝ) ^ (2 * J) * ((2 * J) ! : ℝ) * exp ((J : ℝ) / 80)) * (6 ^ J * (J ! : ℝ)) ≤
      2 * (256 * (J : ℝ)) ^ (6 * J) := by
  have hJB := gen_basic J hJn B F hB0 hB hF0 hF
  set T := 256 * (J : ℝ) with hT
  have hJ4 : (4 : ℝ) ≤ J := by exact_mod_cast hJn
  have hT0 : (1 : ℝ) ≤ T := by rw [hT]; linarith
  have pw : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b h => pow_le_pow_right₀ hT0 h
  have hf2 : (80 : ℝ) ^ (2 * J) * ((2 * J) ! : ℝ) ≤ T ^ (2 * J) := by
    calc (80 : ℝ) ^ (2 * J) * ((2 * J) ! : ℝ) ≤ 80 ^ (2 * J) * ((2 * J : ℕ) : ℝ) ^ (2 * J) := by
          gcongr; exact fact_le' _
      _ = (160 * (J : ℝ)) ^ (2 * J) := by rw [← mul_pow]; push_cast; ring_nf
      _ ≤ T ^ (2 * J) := by gcongr; rw [hT]; linarith
  have he1 : exp ((J : ℝ) / 80) ≤ T ^ J :=
    (exp_le_three _ J (by linarith)).trans (by gcongr; linarith)
  have hf1 : (6 : ℝ) ^ J * (J ! : ℝ) ≤ T ^ J := by
    calc (6 : ℝ) ^ J * (J ! : ℝ) ≤ 6 ^ J * (J : ℝ) ^ J := by gcongr; exact fact_le' _
      _ = (6 * (J : ℝ)) ^ J := by rw [← mul_pow]
      _ ≤ T ^ J := by gcongr; rw [hT]; linarith
  have t2 : F * 2 ^ (J + 1) * (2 * (J + 1 : ℕ) : ℝ) ^ (J + 1) ≤ T ^ (6 * J) := by
    have a1 : (2 : ℝ) ^ (J + 1) * (2 * (J + 1 : ℕ) : ℝ) ^ (J + 1) ≤ T ^ (J + 1) := by
      rw [← mul_pow]; gcongr; push_cast; rw [hT]; nlinarith
    calc F * 2 ^ (J + 1) * (2 * (J + 1 : ℕ) : ℝ) ^ (J + 1)
        = F * (2 ^ (J + 1) * (2 * (J + 1 : ℕ) : ℝ) ^ (J + 1)) := by ring
      _ ≤ T ^ (J + 1) * T ^ (J + 1) := by gcongr
      _ = T ^ (2 * J + 2) := by ring
      _ ≤ T ^ (6 * J) := pw _ _ (by omega)
  have h2T : (2 : ℝ) ≤ T := by rw [hT]; linarith
  have t3 : 2 * (((J + 1 : ℕ) : ℝ) * B + 1) *
      ((80 : ℝ) ^ (2 * J) * ((2 * J) ! : ℝ) * exp ((J : ℝ) / 80)) * (6 ^ J * (J ! : ℝ)) ≤
      T ^ (6 * J) := by
    calc 2 * (((J + 1 : ℕ) : ℝ) * B + 1) *
          ((80 : ℝ) ^ (2 * J) * ((2 * J) ! : ℝ) * exp ((J : ℝ) / 80)) * (6 ^ J * (J ! : ℝ))
        ≤ T * T ^ (J + 2) * (T ^ (2 * J) * T ^ J) * T ^ J := by gcongr
      _ = T ^ (5 * J + 3) := by ring
      _ ≤ T ^ (6 * J) := pw _ _ (by omega)
  linarith
lemma gen_var :
    ((J + 1 : ℕ) : ℝ) ^ 2 * ((1 + ((J + 1 : ℕ) : ℝ)) ^ (J + 1) * (B * 4 ^ J) ^ 2) +
      (F * 2 ^ (J + 1)) ^ 2 * (2 * ((2 * J + 2 : ℕ) : ℝ)) ^ (2 * J + 2) +
      (4 * (((J + 1 : ℕ) : ℝ) * B) ^ 2 + 4) *
        ((80 : ℝ) ^ (4 * J) * ((4 * J) ! : ℝ) * exp (2 * (J : ℝ) / 80)) ≤
      3 * (256 * (J : ℝ)) ^ (16 * J) := by
  have hJB := gen_basic J hJn B F hB0 hB hF0 hF
  set T := 256 * (J : ℝ) with hT
  have hJ4 : (4 : ℝ) ≤ J := by exact_mod_cast hJn
  have hT0 : (1 : ℝ) ≤ T := by rw [hT]; linarith
  have pw : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b h => pow_le_pow_right₀ hT0 h
  have hf4 : (80 : ℝ) ^ (4 * J) * ((4 * J) ! : ℝ) ≤ T ^ (8 * J) := by
    calc (80 : ℝ) ^ (4 * J) * ((4 * J) ! : ℝ) ≤ 80 ^ (4 * J) * ((4 * J : ℕ) : ℝ) ^ (4 * J) := by
          gcongr; exact fact_le' _
      _ = (320 * (J : ℝ)) ^ (4 * J) := by rw [← mul_pow]; push_cast; ring_nf
      _ ≤ (T ^ 2) ^ (4 * J) := by gcongr; rw [hT]; nlinarith
      _ = T ^ (8 * J) := by ring
  have he2 : exp (2 * (J : ℝ) / 80) ≤ T ^ J :=
    (exp_le_three _ J (by linarith)).trans (by gcongr; rw [hT]; linarith)
  have hBc4 : B * 4 ^ J ≤ T ^ (2 * J + 1) := by
    calc B * 4 ^ J ≤ T ^ (J + 1) * T ^ J := by gcongr; rw [hT]; linarith
      _ = T ^ (2 * J + 1) := by ring
  have u1 : ((J + 1 : ℕ) : ℝ) ^ 2 * ((1 + ((J + 1 : ℕ) : ℝ)) ^ (J + 1) * (B * 4 ^ J) ^ 2) ≤
      T ^ (16 * J) := by
    have hJ2 : ((J + 1 : ℕ) : ℝ) ≤ T := by push_cast; rw [hT]; linarith
    have hJ3 : 1 + ((J + 1 : ℕ) : ℝ) ≤ T := by push_cast; rw [hT]; linarith
    calc ((J + 1 : ℕ) : ℝ) ^ 2 * ((1 + ((J + 1 : ℕ) : ℝ)) ^ (J + 1) * (B * 4 ^ J) ^ 2)
        ≤ T ^ 2 * (T ^ (J + 1) * (T ^ (2 * J + 1)) ^ 2) := by gcongr
      _ = T ^ (5 * J + 5) := by ring
      _ ≤ T ^ (16 * J) := pw _ _ (by omega)
  have u2 : (F * 2 ^ (J + 1)) ^ 2 * (2 * ((2 * J + 2 : ℕ) : ℝ)) ^ (2 * J + 2) ≤ T ^ (16 * J) := by
    have a1 : F * 2 ^ (J + 1) ≤ T ^ (J + 1) * T ^ (J + 1) := by
      gcongr; rw [hT]; linarith
    have a2 : (2 * ((2 * J + 2 : ℕ) : ℝ)) ≤ T := by push_cast; rw [hT]; linarith
    calc (F * 2 ^ (J + 1)) ^ 2 * (2 * ((2 * J + 2 : ℕ) : ℝ)) ^ (2 * J + 2)
        ≤ (T ^ (J + 1) * T ^ (J + 1)) ^ 2 * T ^ (2 * J + 2) := by gcongr
      _ = T ^ (6 * J + 6) := by ring
      _ ≤ T ^ (16 * J) := pw _ _ (by omega)
  have u3 : (4 * (((J + 1 : ℕ) : ℝ) * B) ^ 2 + 4) *
      ((80 : ℝ) ^ (4 * J) * ((4 * J) ! : ℝ) * exp (2 * (J : ℝ) / 80)) ≤ T ^ (16 * J) := by
    have a0 : ((J + 1 : ℕ) : ℝ) * B ≤ T ^ (J + 2) := by linarith
    have a1 : 4 * (((J + 1 : ℕ) : ℝ) * B) ^ 2 + 4 ≤ T ^ (2 * J + 5) := by
      have : (((J + 1 : ℕ) : ℝ) * B) ^ 2 ≤ (T ^ (J + 2)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) a0 2
      have e : T ^ (2 * J + 5) = (T ^ (J + 2)) ^ 2 * T := by ring
      have h1 : (1 : ℝ) ≤ (T ^ (J + 2)) ^ 2 := one_le_pow₀ (one_le_pow₀ hT0)
      have h8 : (8 : ℝ) ≤ T := by rw [hT]; linarith
      rw [e]; nlinarith
    calc (4 * (((J + 1 : ℕ) : ℝ) * B) ^ 2 + 4) *
          ((80 : ℝ) ^ (4 * J) * ((4 * J) ! : ℝ) * exp (2 * (J : ℝ) / 80))
        ≤ T ^ (2 * J + 5) * (T ^ (8 * J) * T ^ J) := by gcongr
      _ = T ^ (11 * J + 5) := by ring
      _ ≤ T ^ (16 * J) := pw _ _ (by omega)
  linarith
end Gen
lemma pow_slack (T : ℝ) (hT : 1024 ≤ T) (a b : ℕ) (hab : a + 1 ≤ b) (k : ℝ) (hk : k ≤ 4) :
    k * T ^ a ≤ T ^ b := by
  have hT0 : (1 : ℝ) ≤ T := by linarith
  have h1 : T ^ a * T ≤ T ^ b := by rw [← pow_succ]; exact pow_le_pow_right₀ hT0 hab
  have : (0 : ℝ) ≤ T ^ a := by positivity
  nlinarith
theorem const_final {α c : ℝ} (hα : 0 < α) (hc : 1 ≤ c) :
    c * (256 * (taylorDegree α : ℝ)) ^ (3 * taylorDegree α) +
      |falling α (taylorDegree α + 1)| * 2 ^ (taylorDegree α + 1) *
        (2 * (taylorDegree α + 1 : ℕ) : ℝ) ^ (taylorDegree α + 1) + Cb22 α ≤ estimatorConstant α c ∧
    c ^ 2 * (256 * (taylorDegree α : ℝ)) ^ (4 * taylorDegree α) + C21 α + Cv22 α ≤
      (estimatorConstant α c) ^ 2 := by
  have hJ := taylorDegree_ge α
  have hBc := Bc_le hα
  have hKT := falling_abs_le hα (taylorDegree α + 1) le_rfl
  have hB0 := Bc_nonneg α
  have hJ4 : (4 : ℝ) ≤ taylorDegree α := by
    have h3 : (3 : ℝ) < taylorDegree α := by linarith
    have h4 : 4 ≤ taylorDegree α := by exact_mod_cast h3
    exact_mod_cast h4
  have hJn : 4 ≤ taylorDegree α := by exact_mod_cast hJ4
  have hF : |falling α (taylorDegree α + 1)| ≤ (256 * (taylorDegree α : ℝ)) ^ (taylorDegree α + 1) :=
    hKT.trans (by gcongr; linarith)
  have gb := gen_bias _ hJn _ _ hB0 hBc (abs_nonneg _) hF
  have gv := gen_var _ hJn _ _ hB0 hBc (abs_nonneg _) hF
  unfold Cb22 C21 Cv22 estimatorConstant
  set J := taylorDegree α
  set T := 256 * (J : ℝ) with hT
  have hT1 : 1024 ≤ T := by rw [hT]; linarith
  have hT0 : (1 : ℝ) ≤ T := by linarith
  constructor
  · have h3 : T ^ (3 * J) ≤ T ^ (6 * J) := pow_le_pow_right₀ hT0 (by omega)
    have h6 := pow_slack T hT1 (6 * J) (32 * J) (by omega) 3 (by norm_num)
    have hc6 : T ^ (6 * J) ≤ c * T ^ (6 * J) := le_mul_of_one_le_left (by positivity) hc
    have : c * T ^ (3 * J) ≤ c * T ^ (6 * J) := by gcongr
    have : c * (3 * T ^ (6 * J)) ≤ c * T ^ (32 * J) := by gcongr
    nlinarith
  · have hc2 : (1 : ℝ) ≤ c ^ 2 := by nlinarith
    have e : (c * T ^ (32 * J)) ^ 2 = c ^ 2 * T ^ (64 * J) := by ring
    rw [e]
    have h4 : T ^ (4 * J) ≤ T ^ (16 * J) := pow_le_pow_right₀ hT0 (by omega)
    have h16 := pow_slack T hT1 (16 * J) (64 * J) (by omega) 4 (by norm_num)
    have hpos : (0 : ℝ) ≤ T ^ (16 * J) := by positivity
    have : c ^ 2 * T ^ (4 * J) ≤ c ^ 2 * T ^ (16 * J) := by gcongr
    have : 3 * T ^ (16 * J) ≤ c ^ 2 * (3 * T ^ (16 * J)) := le_mul_of_one_le_left (by positivity) hc2
    have : c ^ 2 * (4 * T ^ (16 * J)) ≤ c ^ 2 * T ^ (64 * J) := by gcongr
    nlinarith
lemma key_var {α c : ℝ} (hα : NonintegerOrder α) (hc : ApproximationConstant α c)
    {d : ℕ} (hd : 1 ≤ d) (Q : Polynomial ℝ) (hQ : IsBestApproximation α (approximationDegree d) Q)
    (lam : ℝ≥0) :
    ∫ z, (W α d Q z - ∫ w, W α d Q w ∂((poissonMeasure lam).prod (poissonMeasure lam))) ^ 2
        ∂((poissonMeasure lam).prod (poissonMeasure lam)) ≤
      (estimatorConstant α c) ^ 2 * ((logScale d) ^ (2 * α) * (d : ℝ) ^ ((1 : ℝ) / 4) +
        if 1 / 2 < α then (lam : ℝ) ^ (2 * α - 1) else 0) := by
  have hα0 := hα.1
  have hv := var_le _ (W α d Q) (integrable_W hα hc hd Q hQ lam) (integrable_W_sq hα hc hd Q hQ lam)
    ((lam : ℝ) ^ α)
  have hm := main_mom hα hc hd Q hQ lam
  have h21 := mom21 hα0 hd lam
  obtain ⟨-, cv⟩ := const_final hα0 hc.1
  have hL := logScale_ge_one hd
  set L := logScale d with hLdef
  set A := L ^ (2 * α) * (d : ℝ) ^ ((1 : ℝ) / 4) with hA
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by exact_mod_cast hd) (by norm_num)
  have hL2a1 : (1 : ℝ) ≤ L ^ (2 * α) := Real.one_le_rpow hL (by linarith)
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  set C := estimatorConstant α c
  set X := c ^ 2 * (256 * (taylorDegree α : ℝ)) ^ (4 * taylorDegree α) with hX
  have hX0 : 0 ≤ X := by positivity
  have hC21 : 0 ≤ C21 α := by unfold C21; have := Bc_nonneg α; positivity
  have hCv : 0 ≤ Cv22 α := by unfold Cv22; have := Bc_nonneg α; positivity
  have hCvA : Cv22 α ≤ Cv22 α * A := le_mul_of_one_le_right hCv hA1
  set E := ∫ y, ind21 lam d y * E2 α lam y ∂(poissonMeasure lam)
  split_ifs with hα2
  · have hlpos : 0 ≤ (lam : ℝ) ^ (2 * α - 1) := by positivity
    have h1 : (X + Cv22 α) * A ≤ C ^ 2 * A :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : C21 α * (lam : ℝ) ^ (2 * α - 1) ≤ C ^ 2 * (lam : ℝ) ^ (2 * α - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hlpos
    have e : C ^ 2 * (A + (lam : ℝ) ^ (2 * α - 1)) = C ^ 2 * A + C ^ 2 * (lam : ℝ) ^ (2 * α - 1) := by ring
    rw [e]
    have e2 : (X + Cv22 α) * A = X * A + Cv22 α * A := by ring
    linarith
  · push Not at hα2
    have h21' : E ≤ C21 α * A := by
      by_cases hlL : (lam : ℝ) < L
      · have : (fun y => ind21 lam d y * E2 α lam y) = fun _ => 0 := by
          funext y; rw [ind21_zero hd hlL y, zero_mul]
        show ∫ y, ind21 lam d y * E2 α lam y ∂(poissonMeasure lam) ≤ C21 α * A
        rw [this, integral_zero]; positivity
      · push Not at hlL
        have hl1 : (1 : ℝ) ≤ lam := le_trans hL hlL
        have : (lam : ℝ) ^ (2 * α - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hl1 (by linarith)
        calc E ≤ C21 α * (lam : ℝ) ^ (2 * α - 1) := h21
          _ ≤ C21 α * 1 := by gcongr
          _ ≤ C21 α * A := by gcongr
    have h1 : (X + C21 α + Cv22 α) * A ≤ C ^ 2 * A := mul_le_mul_of_nonneg_right cv (by linarith)
    have e2 : (X + C21 α + Cv22 α) * A = X * A + C21 α * A + Cv22 α * A := by ring
    rw [add_zero]
    linarith
theorem final (α c : ℝ) (hα : NonintegerOrder α)
    (hc : ApproximationConstant α c) (d : ℕ) (hd : 1 ≤ d)
    (Q : Polynomial ℝ) (hQ : IsBestApproximation α (approximationDegree d) Q)
    (n p : ℝ) (hn : 0 < n) (hp : 0 ≤ p) :
    Integrable (coordinateEstimate α n d Q) (coordinateLaw n p) ∧
    Integrable (fun xy => coordinateEstimate α n d Q xy ^ 2) (coordinateLaw n p) ∧
    |(∫ xy, coordinateEstimate α n d Q xy ∂(coordinateLaw n p)) - Real.rpow p α| ≤
      estimatorConstant α c * Real.rpow (n * logScale d) (-α) ∧
    estimatorVariance (coordinateLaw n p) (coordinateEstimate α n d Q) ≤ (estimatorConstant α c) ^ 2 *
      (Real.rpow (logScale d) (2 * α) * Real.rpow d (1 / 4) / Real.rpow n (2 * α) +
        if 1 / 2 < α then Real.rpow p (2 * α - 1) / n else 0) := by
  have hα0 := hα.1
  set lam : ℝ≥0 := Real.toNNReal (n * p) with hlamdef
  have hlam : (lam : ℝ) = n * p := Real.coe_toNNReal _ (by positivity)
  have hμ : coordinateLaw n p = (poissonMeasure lam).prod (poissonMeasure lam) := rfl
  have hZ : coordinateEstimate α n d Q = fun xy => n ^ (-α) * W α d Q xy :=
    funext fun xy => Z_eq α n hn hd Q xy
  have hL := logScale_ge_one hd
  set L := logScale d with hLdef
  rw [hμ, hZ]
  set μ := (poissonMeasure lam).prod (poissonMeasure lam) with hμdef
  have iW := integrable_W hα hc hd Q hQ lam
  have iW2 := integrable_W_sq hα hc hd Q hQ lam
  rw [← hμdef] at iW iW2
  have hn0 : 0 < n ^ (-α) := Real.rpow_pos_of_pos hn _
  obtain ⟨cb, cv⟩ := const_final hα0 hc.1
  set C := estimatorConstant α c with hC
  have hC0 : 0 ≤ C := by
    rw [hC, estimatorConstant]; have := hc.1; positivity
  have hIW : (∫ xy, W α d Q xy ∂μ) - (lam : ℝ) ^ α = ∫ xy, (W α d Q xy - (lam : ℝ) ^ α) ∂μ := by
    rw [integral_sub iW (integrable_const _)]; simp
  refine ⟨iW.const_mul _, ?_, ?_, ?_⟩
  · have : (fun xy => (n ^ (-α) * W α d Q xy) ^ 2) = fun xy => (n ^ (-α)) ^ 2 * W α d Q xy ^ 2 := by
      funext xy; ring
    rw [this]; exact iW2.const_mul _
  · 
    have hpa : Real.rpow p α = n ^ (-α) * (lam : ℝ) ^ α := by
      rw [hlam, Real.mul_rpow hn.le hp, ← mul_assoc, ← Real.rpow_add hn, neg_add_cancel,
        Real.rpow_zero, one_mul]; rfl
    have hb := main_bias hα hc hd Q hQ lam
    rw [← hLdef, ← hμdef] at hb
    have hLa : 0 < L ^ α := Real.rpow_pos_of_pos (by linarith) α
    rw [integral_const_mul, hpa, ← mul_sub, hIW, abs_mul, abs_of_pos hn0]
    have h1 : |∫ xy, (W α d Q xy - (lam : ℝ) ^ α) ∂μ| ≤ C * L ^ (-α) := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ hLa]
      linarith
    have e : Real.rpow (n * L) (-α) = n ^ (-α) * L ^ (-α) := Real.mul_rpow hn.le (by linarith)
    rw [e]
    calc n ^ (-α) * |∫ xy, (W α d Q xy - (lam : ℝ) ^ α) ∂μ| ≤ n ^ (-α) * (C * L ^ (-α)) := by gcongr
      _ = C * (n ^ (-α) * L ^ (-α)) := by ring
  · 
    unfold estimatorVariance
    have e1 : (fun z => (n ^ (-α) * W α d Q z - ∫ w, n ^ (-α) * W α d Q w ∂μ) ^ 2) =
        fun z => (n ^ (-α)) ^ 2 * (W α d Q z - ∫ w, W α d Q w ∂μ) ^ 2 := by
      funext z; rw [integral_const_mul]; ring
    rw [e1, integral_const_mul]
    have hk := key_var hα hc hd Q hQ lam
    rw [← hμdef, ← hLdef, ← hC] at hk
    have hn2 : (n ^ (-α)) ^ 2 = 1 / n ^ (2 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, one_div, ← Real.rpow_neg hn.le]
      congr 1; push_cast; ring
    have hnpos : 0 < n ^ (2 * α) := Real.rpow_pos_of_pos hn _
    rw [hn2]
    have hgoal : Real.rpow L (2 * α) * Real.rpow (d : ℝ) (1 / 4) / Real.rpow n (2 * α) +
        (if 1 / 2 < α then Real.rpow p (2 * α - 1) / n else 0) =
        (L ^ (2 * α) * (d : ℝ) ^ ((1 : ℝ) / 4) +
          if 1 / 2 < α then (lam : ℝ) ^ (2 * α - 1) else 0) / n ^ (2 * α) := by
      split_ifs with hα2
      · rw [hlam, Real.mul_rpow hn.le hp, add_div]
        congr 1
        rw [div_eq_mul_inv, div_eq_mul_inv]
        have : n ^ (2 * α - 1) * (n ^ (2 * α))⁻¹ = n⁻¹ := by
          rw [← Real.rpow_neg hn.le, ← Real.rpow_add hn, show 2 * α - 1 + -(2 * α) = -1 by ring,
            Real.rpow_neg_one]
        rw [show n ^ (2 * α - 1) * p ^ (2 * α - 1) * (n ^ (2 * α))⁻¹ =
          p ^ (2 * α - 1) * (n ^ (2 * α - 1) * (n ^ (2 * α))⁻¹) by ring, this]; rfl
      · rw [add_zero, add_zero]; rfl
    rw [hgoal]
    calc 1 / n ^ (2 * α) * ∫ z, (W α d Q z - ∫ w, W α d Q w ∂μ) ^ 2 ∂μ
        ≤ 1 / n ^ (2 * α) * (C ^ 2 * (L ^ (2 * α) * (d : ℝ) ^ ((1 : ℝ) / 4) +
          if 1 / 2 < α then (lam : ℝ) ^ (2 * α - 1) else 0)) := by gcongr
      _ = _ := by ring
end CBV
open WangRenyiEntropy.Noninteger in
theorem solution (α c : ℝ) (hα : NonintegerOrder α)
    (hc : ApproximationConstant α c) (d : ℕ) (hd : 1 ≤ d)
    (Q : Polynomial ℝ) (hQ : IsBestApproximation α (approximationDegree d) Q)
    (n p : ℝ) (hn : 0 < n) (hp : 0 ≤ p) :
    let μ := coordinateLaw n p
    let Z := coordinateEstimate α n d Q
    Integrable Z μ ∧ Integrable (fun xy => Z xy ^ 2) μ ∧
    |(∫ xy, Z xy ∂μ) - Real.rpow p α| ≤ estimatorConstant α c * Real.rpow (n * logScale d) (-α) ∧
    estimatorVariance μ Z ≤ (estimatorConstant α c) ^ 2 *
      (Real.rpow (logScale d) (2 * α) * Real.rpow d (1 / 4) / Real.rpow n (2 * α) +
        if 1 / 2 < α then Real.rpow p (2 * α - 1) / n else 0) := by
  intro μ Z
  exact CBV.final α c hα hc d hd Q hQ n p hn hp
