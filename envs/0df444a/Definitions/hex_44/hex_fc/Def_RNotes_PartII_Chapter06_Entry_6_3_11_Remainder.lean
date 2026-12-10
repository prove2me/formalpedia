-- Prove2me | Definitions.hex_44.hex_fc.Def_RNotes_PartII_Chapter06_Entry_6_3_11_Remainder
-- name    : RNotes_PartII_Chapter06_Entry_6_3_11_Remainder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:45:41.804099+00:00
-- url     : https://prove2.me/theorems/44fc9269-9f04-5ecd-9823-1019fd8e79bd
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_11_Remainder
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_11_Remainder` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_11_Remainder of the rnote repository at 968ff9e5.

import Definitions.hex_87.hex_2e.Def_RNotes_PartII_Chapter06_Entry_6_3_11_Analytic
import Definitions.hex_68.hex_d0.Def_RNotes_PartII_Chapter06_Entry_6_6_1_Reversal

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Vanishing of the even-cutoff Entry 6.3.11 remainder

The finite iteration is evaluated on the cofinal even cutoffs `2*N`.
The shifted reciprocal product is split after `2*N` factors. Its remaining
infinite tail is the original right tail, uniformly bounded in its summand
index. The first shifted tail is likewise a subsequence of the original left
tail. Thus all growth in the shift index is confined to a finite block.
A Gaussian weight dominates the exponential bound for that reversed block.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_11_Remainder
open RNotes Filter Entry_6_3_11_Certificate Entry_6_3_11_Analytic
open Entry_6_6_1_Certificate (leftTail rightTail)
open Entry_6_6_1_Analytic (leftTail_tendsto rightTail_tendsto)
open scoped Topology

/-- Shifting the parameter advances the first tail by an even number of
factors, with no product cancellation. -/
theorem leftTail_even_shift (a q : ℂ) (N n : ℕ) :
    leftTail (a*q^(2*N)) q n = leftTail a q (n+2*N) := by
  unfold leftTail
  congr 1
  rw [show n+2*N+1 = 2*N+(n+1) by omega, pow_add]
  ring

/-- Splitting the shifted reciprocal product leaves exactly the original
right tail. Only scalar powers of the nonzero base are cancelled. -/
theorem rightTail_even_shift (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N n : ℕ) :
    rightTail (a*q^(2*N)) q n =
      Upstream.finiteQPoch (-(q^(n+1)/(a*q^(2*N)))) q (2*N)*rightTail a q n := by
  unfold rightTail
  rw [qPochhammerInfinity_eq_finite_mul_shift _ q hq (2*N)]
  congr 2
  field_simp [ha,hq0]

/-- The three original coefficient sequences have simultaneous constant
bounds. The proof uses their proved limits, not nonvanishing of products. -/
theorem exists_original_factor_bounds (a q : ℂ) (hq : ‖q‖ < 1) :
    ∃ P L R : ℝ, 0 ≤ P ∧ 0 ≤ L ∧ 0 ≤ R ∧
      (∀ n, ‖oddPrefix q n‖ ≤ P) ∧
      (∀ n, ‖leftTail a q n‖ ≤ L) ∧
      (∀ n, ‖rightTail a q n‖ ≤ R) := by
  obtain ⟨P,hP⟩ := (Metric.isBounded_range_of_tendsto _ (oddPrefix_tendsto q hq)).exists_norm_le
  obtain ⟨L,hL⟩ := (Metric.isBounded_range_of_tendsto _ (leftTail_tendsto a q hq)).exists_norm_le
  obtain ⟨R,hR⟩ := (Metric.isBounded_range_of_tendsto _ (rightTail_tendsto a q hq)).exists_norm_le
  have hp n := hP _ ⟨n,rfl⟩
  have hl n := hL _ ⟨n,rfl⟩
  have hr n := hR _ ⟨n,rfl⟩
  exact ⟨P,L,R,(norm_nonneg _).trans (hp 0),(norm_nonneg _).trans (hl 0),
    (norm_nonneg _).trans (hr 0),hp,hl,hr⟩

/-- A finite-block bound propagates through the geometric summand majorant.
The constants for the other three factors are independent of the shift. -/
private theorem shifted_series_bound (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (N : ℕ)
    (P L R B : ℝ) (hP : 0 ≤ P) (hL : 0 ≤ L) (_hR : 0 ≤ R) (hB : 0 ≤ B)
    (hp : ∀ n, ‖oddPrefix q n‖ ≤ P)
    (hl : ∀ n, ‖leftTail a q n‖ ≤ L)
    (hr : ∀ n, ‖rightTail a q n‖ ≤ R)
    (hb : ∀ n, ‖Upstream.finiteQPoch (-(q^(n+1)/(a*q^(2*N)))) q (2*N)‖ ≤ B) :
    ‖continuedLeftSeries (a*q^(2*N)) q‖ ≤ (P*L*R/(1-‖q‖))*B := by
  have hterm (n : ℕ) : ‖continuedLeftTerm (a*q^(2*N)) q n‖ ≤ (P*L*R*B)*‖q‖^n := by
    unfold continuedLeftTerm
    rw [leftTail_even_shift, rightTail_even_shift a q ha hq hq0]
    simp only [norm_mul, norm_pow]
    calc
      _ ≤ ((P*‖q‖^n)*L)*(B*R) :=
        mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hp n) (pow_nonneg (norm_nonneg q) n)) (norm_nonneg _)
          |>.trans (mul_le_mul_of_nonneg_left (hl (n+2*N)) (mul_nonneg hP (pow_nonneg (norm_nonneg q) n))))
          (mul_le_mul (hb n) (hr n) (norm_nonneg _) hB)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          (mul_nonneg (mul_nonneg hP (pow_nonneg (norm_nonneg q) n)) hL)
      _ = _ := by ring
  have hg := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (P*L*R*B)
  have hs := continuedLeftTerm_summable (a*q^(2*N)) q hq
  calc
    ‖continuedLeftSeries (a*q^(2*N)) q‖ ≤ ∑' n, ‖continuedLeftTerm (a*q^(2*N)) q n‖ :=
      norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n : ℕ, (P*L*R*B)*‖q‖^n := hs.norm.tsum_le_tsum hterm hg
    _ = (P*L*R/(1-‖q‖))*B := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg q) hq]
      ring

/-- The reciprocal block's inverse Gaussian growth cancels two of the
four quadratic powers in the recurrence weight. -/
private theorem gaussian_normalization (A r B : ℝ) (hr : r ≠ 0) (N : ℕ) :
    A^(4*N)*r^(4*N^2)*(B^(2*N)*r⁻¹^(2*N^2)) =
      (A^4*B^2)^N*r^(2*N^2) := by
  have hp : r^(4*N^2) = r^(2*N^2)*r^(2*N^2) := by
    rw [← pow_add]
    congr 1
    omega
  have hi : r^(2*N^2)*r⁻¹^(2*N^2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hr, one_pow]
  rw [hp, mul_pow, ← pow_mul, ← pow_mul]
  calc
    _ = (A^4)^N*(B^2)^N*r^(2*N^2)*(r^(2*N^2)*r⁻¹^(2*N^2)) := by
      simp only [pow_mul]
      ring
    _ = _ := by rw [hi]; simp only [pow_mul, mul_one]

/-- A Gaussian bound for the normalized remainder on the entire punctured
source disk. The exponential factor is deliberately coarse; it suffices for
convergence for every nonzero parameter and retains all product zeros. -/
theorem normalized_remainder_bound (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      ‖(-1 : ℂ)^(2*N)*a^(4*N)*q^(4*N^2)*continuedLeftSeries (a*q^(2*N)) q‖ ≤
        C*(‖a‖^4*(((1+‖a‖)*‖a‖⁻¹)^2))^N*‖q‖^(2*N^2) := by
  obtain ⟨P,L,R,hP,hL,hR,hp,hl,hr⟩ := exists_original_factor_bounds a q hq
  let C := P*L*R/(1-‖q‖)
  have hC : 0 ≤ C := div_nonneg (mul_nonneg (mul_nonneg hP hL) hR) (sub_nonneg.mpr hq.le)
  refine ⟨C,hC,?_⟩
  intro N
  let B := (1+‖a‖)*‖a‖⁻¹
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hg := shifted_series_bound a q ha hq hq0 N P L R
    (B^(2*N)*‖q‖⁻¹^(2*N^2)) hP hL hR (by positivity) hp hl hr
    (fun n => Entry_6_6_1_Reversal.reciprocal_block_norm_bound a q ha hq0 hq N n)
  calc
    _ = ‖a‖^(4*N)*‖q‖^(4*N^2)*‖continuedLeftSeries (a*q^(2*N)) q‖ := by
      simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    _ ≤ ‖a‖^(4*N)*‖q‖^(4*N^2)*(C*(B^(2*N)*‖q‖⁻¹^(2*N^2))) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = C*(‖a‖^4*B^2)^N*‖q‖^(2*N^2) := by
      calc
        _ = C*(‖a‖^(4*N)*‖q‖^(4*N^2)*(B^(2*N)*‖q‖⁻¹^(2*N^2))) := by ring
        _ = _ := by rw [gaussian_normalization _ _ _ (norm_ne_zero_iff.mpr hq0)]; ring

/-- The exact normalized iteration remainder at the even cutoffs tends to zero. The bound is
an exponential times `‖q‖^(N²)`, whose summability is the existing Gaussian
partial-theta estimate; no regularity of the clearing product is needed. -/
theorem normalized_remainder_tendsto (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Tendsto (fun N : ℕ => (-1 : ℂ)^(2*N)*a^(4*N)*q^(4*N^2)*
      continuedLeftSeries (a*q^(2*N)) q) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := normalized_remainder_bound a q ha hq hq0
  have hs := (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square
    (‖a‖^4*(((1+‖a‖)*‖a‖⁻¹)^2)) q (by positivity) hq).mul_left C
  have ht := hs.tendsto_atTop_zero
  simp only [norm_pow] at ht
  have hb (n : ℕ) : ‖(-1 : ℂ)^(2*n)*a^(4*n)*q^(4*n^2)*continuedLeftSeries (a*q^(2*n)) q‖ ≤
      C*(‖a‖^4*(((1+‖a‖)*‖a‖⁻¹)^2))^n*‖q‖^(n^2) := by
    apply (hbound n).trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega : n^2 ≤ 2*n^2))
      (by positivity)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) hb
  simpa only [mul_assoc] using ht

end RNotes.PartII.Chapter06.Entry_6_3_11_Remainder


