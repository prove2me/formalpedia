-- Prove2me | Definitions.hex_a2.hex_7c.Def_RNotes_PartI_Chapter02_RRRealConvergence
-- name    : RNotes_PartI_Chapter02_RRRealConvergence
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:36:03.487154+00:00
-- url     : https://prove2.me/theorems/a27c06a8-7216-526d-8f44-0a48738868a3
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.RRRealConvergence
-- statement:
--   Support module `RNotes.PartI.Chapter02.RRRealConvergence` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 34 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.RRRealConvergence of the rnote repository at 163a232e.

import Definitions.hex_99.hex_22.Def_RNotes_PartI_Chapter02_Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Real convergence of the Rogers--Ramanujan approximants (Q16894)

For |x| < 1 every literal backward tail is bounded below by
1 - |x|. The alternating-sign case uses an additional invariant:
if the first numerator is nonnegative, the whole tail is at least 1.

We compare arbitrary finite extensions using a finite product error
majorant, then use the ratio test and real completeness. This proves
convergence of the actual rrApprox and srApprox in Chapter02.Basic,
with positive limits and explicit quantitative bounds.

Key results:
1. gap: the uniform bound 1 - |x|
2. cfTail_bounds: uniform lower/upper bounds and sign-sensitive bound
3. cfTail_pos, cfTail_ne_zero: positivity and nonvanishing
4. tailError: explicit error majorant for arbitrary extensions
5. cfTail_extension_error: error bound for finite extensions
6. tailError_summable, tailError_tendsto_zero: ratio-test proof
7. cfTail_cauchy, cfTail_exists_limit: Cauchy sequence and limit existence
8. rrApprox_bounds, srApprox_bounds: bounds for scaled reciprocals
9. rrApprox_quantitative, srApprox_quantitative: convergence with error bounds
10. rrApprox_tendsto_pos, srApprox_tendsto_pos: convergence to positive limits
11. rrApprox_tendsto_R, srApprox_tendsto_S: identification with existing definitions
-/

namespace RNotes.PartI.Chapter02.RRRealConvergence

open Filter Topology
open scoped BigOperators
open RNotes.PartI.Chapter02

noncomputable def gap (x : ℝ) : ℝ := 1 - |x|

lemma gap_pos (x : ℝ) (hx : |x| < 1) : 0 < gap x := by
  exact sub_pos.mpr hx

lemma gap_le_one (x : ℝ) : gap x ≤ 1 := by
  unfold gap
  linarith only [abs_nonneg x]

lemma one_le_inv_gap (x : ℝ) (hx : |x| < 1) :
    (1 : ℝ) ≤ 1 / gap x := by
  apply (le_div_iff₀ (gap_pos x hx)).2
  simpa only [one_mul] using gap_le_one x

private lemma abs_power_le_abs (x : ℝ) (hx : |x| < 1)
    (k : ℕ) : |x ^ (k+1)| ≤ |x| := by
  rw [abs_pow, pow_succ]
  calc
    |x| ^ k * |x| ≤ 1 * |x| :=
      mul_le_mul_of_nonneg_right
        (pow_le_one₀ (abs_nonneg x) hx.le) (abs_nonneg x)
    _ = |x| := one_mul _

/-- Uniform lower/upper bounds and the sign-sensitive auxiliary bound. -/
theorem cfTail_bounds (x : ℝ) (hx : |x| < 1) :
    ∀ n k : ℕ,
      gap x ≤ cfTail x n k ∧
      cfTail x n k ≤ 1 / gap x ∧
      (0 ≤ x^(k+1) → 1 ≤ cfTail x n k) := by
  have hd : 0 < gap x := gap_pos x hx
  have hd1 : gap x ≤ 1 := gap_le_one x
  have hu1 : (1 : ℝ) ≤ 1 / gap x := one_le_inv_gap x hx
  intro n
  induction n with
  | zero =>
      intro k
      change gap x ≤ 1 ∧
        (1 : ℝ) ≤ 1/gap x ∧ (0 ≤ x^(k+1) → (1:ℝ) ≤ 1)
      exact ⟨hd1, hu1, fun _ => le_rfl⟩
  | succ n ih =>
      intro k
      let u := cfTail x n (k+1)
      have hu : gap x ≤ u := (ih (k+1)).1
      have hup : 0 < u := lt_of_lt_of_le hd hu
      have hpw := abs_power_le_abs x hx k
      have hupper : x^(k+1)/u ≤ |x|/gap x := by
        calc
          x^(k+1)/u ≤ |x^(k+1)|/u :=
            div_le_div_of_nonneg_right (le_abs_self _) hup.le
          _ ≤ |x|/u :=
            div_le_div_of_nonneg_right hpw hup.le
          _ ≤ |x|/gap x :=
            div_le_div_of_nonneg_left (abs_nonneg x) hd hu
      have huEq : 1 + |x|/gap x = 1/gap x := by
        have hsum : gap x + |x| = 1 := by unfold gap; ring
        calc
          _ = (gap x + |x|)/gap x := by
            field_simp [ne_of_gt hd] <;> ring
          _ = _ := by rw [hsum]
      have hlow : -|x| ≤ x^(k+1)/u := by
        by_cases hsign : 0 ≤ x^(k+1)
        · exact le_trans (neg_nonpos.mpr (abs_nonneg x))
            (div_nonneg hsign hup.le)
        · have hxneg : x < 0 := by
            by_contra! hn
            exact hsign (pow_nonneg hn _)
          have hnext : 0 ≤ x^(k+2) := by
            rw [show k+2 = (k+1)+1 by omega, pow_succ]
            exact mul_nonneg_of_nonpos_of_nonpos
              (le_of_not_ge hsign) hxneg.le
          have huone : 1 ≤ u := (ih (k+1)).2.2 hnext
          have hm : -|x| * u ≤ -|x| := by
            simpa only [mul_one] using
              mul_le_mul_of_nonpos_left huone
                (neg_nonpos.mpr (abs_nonneg x))
          apply (le_div_iff₀ hup).2
          exact hm.trans ((neg_le_neg hpw).trans (neg_abs_le _))
      change gap x ≤ 1 + x^(k+1)/u ∧
        1+x^(k+1)/u ≤ 1/gap x ∧
        (0 ≤ x^(k+1) → 1 ≤ 1+x^(k+1)/u)
      refine ⟨?_, ?_, ?_⟩
      · unfold gap
        linarith only [hlow]
      · calc
          1+x^(k+1)/u ≤ 1+|x|/gap x :=
            by linarith only [hupper]
          _ = _ := huEq
      · intro hsign
        have hn := div_nonneg hsign hup.le
        linarith only [hn]

theorem cfTail_pos (x : ℝ) (hx : |x| < 1) (n k : ℕ) :
    0 < cfTail x n k :=
  lt_of_lt_of_le (gap_pos x hx) (cfTail_bounds x hx n k).1

theorem cfTail_ne_zero (x : ℝ) (hx : |x| < 1) (n k : ℕ) :
    cfTail x n k ≠ 0 :=
  ne_of_gt (cfTail_pos x hx n k)

/-- Uniform reciprocal-difference estimate on the positive half-line. -/
private lemma div_sub_div_abs_le (a u v d : ℝ)
    (hd : 0 < d) (hu : d ≤ u) (hv : d ≤ v) :
    |a/u-a/v| ≤ (|a|/d^2)*|u-v| := by
  have hu0 : 0 < u := lt_of_lt_of_le hd hu
  have hv0 : 0 < v := lt_of_lt_of_le hd hv
  have hp : d^2 ≤ u*v := by
    simpa only [pow_two] using mul_le_mul hu hv hd.le hu0.le
  have he : a/u-a/v = a*(v-u)/(u*v) := by
    field_simp [ne_of_gt hu0, ne_of_gt hv0] <;> ring
  rw [he]
  simp only [abs_div, abs_mul, abs_of_pos hu0, abs_of_pos hv0,
    abs_sub_comm v u]
  calc
    |a| * |u-v| / (u*v) ≤ |a| * |u-v| / d^2 :=
      div_le_div_of_nonneg_left
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (pow_pos hd _) hp
    _ = (|a|/d^2)*|u-v| := by ring

/-- Lipschitz factor of the kth backward step. -/
noncomputable def tailFactor (x : ℝ) (k : ℕ) : ℝ :=
  |x|^(k+1) / (gap x)^2

lemma tailFactor_nonneg (x : ℝ) (k : ℕ) : 0 ≤ tailFactor x k := by
  unfold tailFactor
  positivity

lemma cfTail_step_diff_le (x : ℝ) (hx : |x| < 1)
    (n m k : ℕ) :
    |cfTail x (n+1) k - cfTail x (m+1) k| ≤
      tailFactor x k *
        |cfTail x n (k+1) - cfTail x m (k+1)| := by
  let a := x^(k+1)
  let u := cfTail x n (k+1)
  let v := cfTail x m (k+1)
  change |(1+a/u)-(1+a/v)| ≤ tailFactor x k * |u-v|
  rw [show (1+a/u)-(1+a/v) = a/u-a/v by ring]
  have h := div_sub_div_abs_le a u v (gap x) (gap_pos x hx)
    (cfTail_bounds x hx n (k+1)).1
    (cfTail_bounds x hx m (k+1)).1
  simpa only [a, abs_pow, tailFactor] using h

/-- An explicit error majorant for arbitrary extensions of a depth-n tail. -/
noncomputable def tailError (x : ℝ) (k n : ℕ) : ℝ :=
  (2/gap x) * ∏ i ∈ Finset.range n, tailFactor x (k+i)

lemma tailError_nonneg (x : ℝ) (hx : |x| < 1) (k n : ℕ) :
    0 ≤ tailError x k n := by
  unfold tailError
  exact mul_nonneg (div_nonneg (by norm_num) (gap_pos x hx).le)
    (Finset.prod_nonneg (fun i _ => tailFactor_nonneg x (k+i)))

@[simp] lemma tailError_zero (x : ℝ) (k : ℕ) :
    tailError x k 0 = 2/gap x := by
  simp [tailError]

lemma tailError_front (x : ℝ) (k n : ℕ) :
    tailError x k (n+1) =
      tailFactor x k * tailError x (k+1) n := by
  unfold tailError
  rw [Finset.prod_range_succ']
  have he :
      (fun i : ℕ => tailFactor x (k+(i+1))) =
        (fun i : ℕ => tailFactor x (k+1+i)) := by
    funext i
    rw [show k+(i+1) = k+1+i by omega]
  rw [he]
  simp only [Nat.add_zero]
  ring

lemma tailError_succ (x : ℝ) (k n : ℕ) :
    tailError x k (n+1) =
      tailError x k n * tailFactor x (k+n) := by
  unfold tailError
  rw [Finset.prod_range_succ]
  ring

/-- Comparing a finite tail to any longer finite tail, uniformly in the
extension length. -/
theorem cfTail_extension_error (x : ℝ) (hx : |x| < 1) :
    ∀ n m k : ℕ,
      |cfTail x (n+m) k - cfTail x n k| ≤ tailError x k n := by
  intro n
  induction n with
  | zero =>
      intro m k
      simp only [Nat.zero_add, cfTail, tailError_zero]
      have hu := (cfTail_bounds x hx m k).2.1
      have hp := (cfTail_pos x hx m k).le
      have hi := one_le_inv_gap x hx
      rw [show (2:ℝ)/gap x = 2*(1/gap x) by ring]
      apply abs_le.mpr
      constructor <;> linarith only [hu, hp, hi]
  | succ n ih =>
      intro m k
      rw [show n+1+m = (n+m)+1 by omega]
      calc
        _ ≤ tailFactor x k *
              |cfTail x (n+m) (k+1) - cfTail x n (k+1)| :=
          cfTail_step_diff_le x hx (n+m) n k
        _ ≤ tailFactor x k * tailError x (k+1) n :=
          mul_le_mul_of_nonneg_left (ih m (k+1))
            (tailFactor_nonneg x k)
        _ = tailError x k (n+1) := (tailError_front x k n).symm

/-- The factors of the error majorant tend to zero. -/
lemma tailFactor_tendsto_zero (x : ℝ) (hx : |x| < 1) (k : ℕ) :
    Tendsto (fun n : ℕ => tailFactor x (k+n)) atTop (𝓝 0) := by
  have hs : Tendsto (fun n : ℕ => k+n+1) atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro b
    exact ⟨b, fun n hn => by omega⟩
  have hp : Tendsto (fun n : ℕ => |x|^(k+n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x) hx).comp hs
  simpa only [tailFactor, zero_div] using hp.div_const ((gap x)^2)

/-- Ratio-test proof: the nonnegative error majorant is summable,
and hence tends to zero. -/
theorem tailError_summable (x : ℝ) (hx : |x| < 1) (k : ℕ) :
    Summable (tailError x k) := by
  have hf : ∀ᶠ n : ℕ in atTop, tailFactor x (k+n) ≤ (1/2 : ℝ) :=
    (tailFactor_tendsto_zero x hx k).eventually
      (eventually_le_nhds (by norm_num : (0:ℝ) < 1/2))
  apply summable_of_ratio_norm_eventually_le
    (r := (1/2 : ℝ)) (by norm_num)
  filter_upwards [hf] with n hn
  simp only [Real.norm_eq_abs,
    abs_of_nonneg (tailError_nonneg x hx k (n+1)),
    abs_of_nonneg (tailError_nonneg x hx k n)]
  rw [tailError_succ]
  calc
    tailError x k n * tailFactor x (k+n) ≤
        tailError x k n * (1/2) :=
      mul_le_mul_of_nonneg_left hn (tailError_nonneg x hx k n)
    _ = _ := by ring

theorem tailError_tendsto_zero (x : ℝ) (hx : |x| < 1) (k : ℕ) :
    Tendsto (tailError x k) atTop (𝓝 0) :=
  (tailError_summable x hx k).tendsto_atTop_zero

theorem cfTail_cauchy (x : ℝ) (hx : |x| < 1) (k : ℕ) :
    CauchySeq (fun n : ℕ => cfTail x n k) := by
  apply Metric.cauchySeq_iff'.2
  intro ε hε
  have he : ∀ᶠ n : ℕ in atTop, tailError x k n < ε :=
    (tailError_tendsto_zero x hx k).eventually
      (eventually_lt_nhds hε)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp he
  refine ⟨N, ?_⟩
  intro n hn
  have hh := cfTail_extension_error x hx N (n-N) k
  rw [show N+(n-N) = n by omega] at hh
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hh (hN N le_rfl)

/-- Actual convergence of the literal tails, with closed interval bounds
and an explicit error bound for every depth. -/
theorem cfTail_exists_limit (x : ℝ) (hx : |x| < 1) (k : ℕ) :
    ∃ t : ℝ,
      Tendsto (fun n : ℕ => cfTail x n k) atTop (𝓝 t) ∧
      gap x ≤ t ∧ t ≤ 1/gap x ∧
      ∀ n : ℕ, |t-cfTail x n k| ≤ tailError x k n := by
  obtain ⟨t, ht⟩ := cauchySeq_tendsto_of_complete (cfTail_cauchy x hx k)
  have hlo : gap x ≤ t := by
    exact le_of_tendsto_of_tendsto tendsto_const_nhds ht
      (Eventually.of_forall (fun n => (cfTail_bounds x hx n k).1))
  have hup : t ≤ 1/gap x := by
    exact le_of_tendsto ht
      (Eventually.of_forall (fun n => (cfTail_bounds x hx n k).2.1))
  refine ⟨t, ht, hlo, hup, ?_⟩
  intro n
  have hs : Tendsto (fun m : ℕ => n+m) atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro b
    exact ⟨b, fun m hm => by omega⟩
  have hd : Tendsto (fun m : ℕ => cfTail x (n+m) k - cfTail x n k)
      atTop (𝓝 (t-cfTail x n k)) :=
    (ht.comp hs).sub tendsto_const_nhds
  have ha : Tendsto (fun m : ℕ => |cfTail x (n+m) k-cfTail x n k|)
      atTop (𝓝 |t-cfTail x n k|) := hd.abs
  exact le_of_tendsto ha
    (Eventually.of_forall (fun m => cfTail_extension_error x hx n m k))

/-- Bounds for the scaled reciprocal of a number in [d,1/d]. -/
private lemma scaled_bounds (a d t : ℝ)
    (ha : 0 < a) (hd : 0 < d)
    (hl : d ≤ t) (hu : t ≤ 1/d) :
    a*d ≤ a/t ∧ a/t ≤ a/d := by
  have ht : 0 < t := lt_of_lt_of_le hd hl
  have hdt : d*t ≤ 1 := by
    have hh := (le_div_iff₀ hd).1 hu
    simpa only [mul_comm] using hh
  constructor
  · apply (le_div_iff₀ ht).2
    calc
      (a*d)*t = a*(d*t) := by ring
      _ ≤ a*1 := mul_le_mul_of_nonneg_left hdt ha.le
      _ = a := mul_one _
  · exact div_le_div_of_nonneg_left ha.le hd hl

theorem scaled_cfTail_bounds (x a : ℝ) (hx : |x| < 1) (ha : 0 < a)
    (n : ℕ) :
    a*gap x ≤ a/cfTail x n 0 ∧ a/cfTail x n 0 ≤ a/gap x :=
  scaled_bounds a (gap x) (cfTail x n 0) ha (gap_pos x hx)
    (cfTail_bounds x hx n 0).1 (cfTail_bounds x hx n 0).2.1

theorem scaled_cfTail_limit (x a : ℝ) (hx : |x| < 1) (ha : 0 < a) :
    ∃ r : ℝ,
      Tendsto (fun n : ℕ => a/cfTail x n 0) atTop (𝓝 r) ∧
      a*gap x ≤ r ∧ r ≤ a/gap x ∧
      ∀ n : ℕ, |a/cfTail x n 0-r| ≤
        (a/(gap x)^2)*tailError x 0 n := by
  obtain ⟨t,ht,hlo,hup,herr⟩ := cfTail_exists_limit x hx 0
  have hd : 0 < gap x := gap_pos x hx
  have ht0 : 0 < t := lt_of_lt_of_le hd hlo
  have hlim : Tendsto (fun n : ℕ => a/cfTail x n 0)
      atTop (𝓝 (a/t)) :=
    (tendsto_const_nhds (x := a)).div ht (ne_of_gt ht0)
  obtain ⟨hrl,hru⟩ := scaled_bounds a (gap x) t ha hd hlo hup
  refine ⟨a/t,hlim,hrl,hru,?_⟩
  intro n
  have h := div_sub_div_abs_le a (cfTail x n 0) t (gap x) hd
    (cfTail_bounds x hx n 0).1 hlo
  rw [abs_of_pos ha] at h
  have hn : |cfTail x n 0-t| ≤ tailError x 0 n := by
    rw [abs_sub_comm]
    exact herr n
  exact h.trans (mul_le_mul_of_nonneg_left hn
    (div_nonneg ha.le (sq_nonneg _)))

/-! ## Literal Chapter 2 approximants -/

theorem rrApprox_bounds (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (n : ℕ) :
    q^((1:ℝ)/5)*(1-q) ≤ rrApprox q n ∧
      rrApprox q n ≤ q^((1:ℝ)/5)/(1-q) := by
  have hx : |q| < 1 := by simpa only [abs_of_pos hq] using hq1
  simpa only [rrApprox, gap, abs_of_pos hq] using
    scaled_cfTail_bounds q (q^((1:ℝ)/5)) hx
      (Real.rpow_pos_of_pos hq _) n

theorem srApprox_bounds (q : ℝ) (hq : 0 < q) (hq1 : q < 1)
    (n : ℕ) :
    q^((1:ℝ)/5)*(1-q) ≤ srApprox q n ∧
      srApprox q n ≤ q^((1:ℝ)/5)/(1-q) := by
  have hx : |(-q:ℝ)| < 1 := by
    simpa only [abs_neg, abs_of_pos hq] using hq1
  simpa only [srApprox, gap, abs_neg, abs_of_pos hq] using
    scaled_cfTail_bounds (-q) (q^((1:ℝ)/5)) hx
      (Real.rpow_pos_of_pos hq _) n

theorem rrApprox_quantitative (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ∃ r : ℝ, Tendsto (rrApprox q) atTop (𝓝 r) ∧
      q^((1:ℝ)/5)*(1-q) ≤ r ∧ r ≤ q^((1:ℝ)/5)/(1-q) ∧
      ∀ n : ℕ, |rrApprox q n-r| ≤
        (q^((1:ℝ)/5)/(1-q)^2)*tailError q 0 n := by
  have hx : |q| < 1 := by simpa only [abs_of_pos hq] using hq1
  first | exact scaled_cfTail_limit q (q^((1:ℝ)/5)) hx (Real.rpow_pos_of_pos hq _)
        | (have hsimpa_aux := scaled_cfTail_limit q (q^((1:ℝ)/5)) hx (Real.rpow_pos_of_pos hq _); simp only [rrApprox, gap, abs_of_pos hq] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := scaled_cfTail_limit q (q^((1:ℝ)/5)) hx (Real.rpow_pos_of_pos hq _); simp only [rrApprox, gap, abs_of_pos hq] at hsimpa_aux ⊢; exact hsimpa_aux)
        | simpa only [rrApprox, gap, abs_of_pos hq] using scaled_cfTail_limit q (q^((1:ℝ)/5)) hx (Real.rpow_pos_of_pos hq _)

theorem srApprox_quantitative (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ∃ s : ℝ, Tendsto (srApprox q) atTop (𝓝 s) ∧
      q^((1:ℝ)/5)*(1-q) ≤ s ∧ s ≤ q^((1:ℝ)/5)/(1-q) ∧
      ∀ n : ℕ, |srApprox q n-s| ≤
        (q^((1:ℝ)/5)/(1-q)^2)*tailError (-q) 0 n := by
  have hx : |(-q:ℝ)| < 1 := by
    simpa only [abs_neg, abs_of_pos hq] using hq1
  first | exact scaled_cfTail_limit (-q) (q^((1:ℝ)/5)) hx (Real.rpow_pos_of_pos hq _)
        | (have hsimpa_aux := scaled_cfTail_limit (-q) (q^((1:ℝ)/5)) hx (Real.rpow_pos_of_pos hq _); simp only [srApprox, gap, abs_neg, abs_of_pos hq] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := scaled_cfTail_limit (-q) (q^((1:ℝ)/5)) hx (Real.rpow_pos_of_pos hq _); simp only [srApprox, gap, abs_neg, abs_of_pos hq] at hsimpa_aux ⊢; exact hsimpa_aux)
        | simpa only [srApprox, gap, abs_neg, abs_of_pos hq] using scaled_cfTail_limit (-q) (q^((1:ℝ)/5)) hx (Real.rpow_pos_of_pos hq _)

/-- Core theorem: actual real RR convergence to a strictly positive limit. -/
theorem rrApprox_tendsto_pos (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ∃ r : ℝ, Tendsto (rrApprox q) atTop (𝓝 r) ∧ 0 < r := by
  obtain ⟨r,hr,hl,_,_⟩ := rrApprox_quantitative q hq hq1
  exact ⟨r,hr,lt_of_lt_of_le
    (mul_pos (Real.rpow_pos_of_pos hq _) (sub_pos.mpr hq1)) hl⟩

/-- Core theorem: actual negative-nome RR convergence to a strictly
positive limit, with the real positive fifth-root normalization of S. -/
theorem srApprox_tendsto_pos (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    ∃ s : ℝ, Tendsto (srApprox q) atTop (𝓝 s) ∧ 0 < s := by
  obtain ⟨s,hs,hl,_,_⟩ := srApprox_quantitative q hq hq1
  exact ⟨s,hs,lt_of_lt_of_le
    (mul_pos (Real.rpow_pos_of_pos hq _) (sub_pos.mpr hq1)) hl⟩

/-- Identify the actual limit with the existing limUnder definition R. -/
theorem rrApprox_tendsto_R (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (rrApprox q) atTop (𝓝 (R q)) ∧ 0 < R q := by
  obtain ⟨r,hr,hp⟩ := rrApprox_tendsto_pos q hq hq1
  rw [R_eq_of_tendsto hr]
  exact ⟨hr,hp⟩

/-- Identify the actual limit with the existing limUnder definition S. -/
theorem srApprox_tendsto_S (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (srApprox q) atTop (𝓝 (S q)) ∧ 0 < S q := by
  obtain ⟨s,hs,hp⟩ := srApprox_tendsto_pos q hq hq1
  rw [S_eq_of_tendsto hs]
  exact ⟨hs,hp⟩

end RNotes.PartI.Chapter02.RRRealConvergence


