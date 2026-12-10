-- Prove2me | Definitions.hex_81.hex_db.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Remainder
-- name    : RNotes_PartII_Chapter06_Entry_6_3_15_Remainder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:47:57.435193+00:00
-- url     : https://prove2.me/theorems/81db44c8-bbea-5a9b-842e-d42839922319
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_15_Remainder
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_15_Remainder` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_15_Remainder of the rnote repository at 968ff9e5.

import Definitions.hex_0a.hex_a6.Def_RNotes_PartII_Chapter06_Entry_6_3_15_Iteration
import Definitions.hex_44.hex_fc.Def_RNotes_PartII_Chapter06_Entry_6_3_11_Remainder

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Gaussian control of the shared Entry 6.3.9/6.3.15 remainder

Even iteration cutoffs reuse the established finite reciprocal-block bound
at base q-squared. The remaining numerator and tails have bounds independent
of the orbit index. Eight quadratic q-powers remain after the block growth
is cancelled, so no restriction on the initial parameter size is needed.
-/
namespace RNotes.PartII.Chapter06.Entry_6_3_15_Remainder
open RNotes Filter Entry_6_3_15_Certificate Entry_6_3_15_Analytic Entry_6_3_15_Iteration
open Entry_6_6_1_Certificate (leftTail rightTail)
open Entry_6_6_1_Analytic (leftTail_tendsto rightTail_tendsto)
open scoped BigOperators Topology

/-- The fixed odd-prefix sequence and the two original tails have simultaneous bounds. -/
theorem exists_factor_bounds (a q : ℂ) (hq : ‖q‖ < 1) :
    ∃ P L R : ℝ,0≤P ∧ 0≤L ∧ 0≤R ∧
      (∀ n,‖oddPrefix q n‖≤P) ∧
      (∀ n,‖leftTail a (q^2) n‖≤L) ∧ (∀ n,‖rightTail a (q^2) n‖≤R) := by
  obtain ⟨P,hP⟩ := (Metric.isBounded_range_of_tendsto _ (oddPrefix_tendsto q hq)).exists_norm_le
  obtain ⟨L,hL⟩ := (Metric.isBounded_range_of_tendsto _ (leftTail_tendsto a (q^2) (norm_sq_lt q hq))).exists_norm_le
  obtain ⟨R,hR⟩ := (Metric.isBounded_range_of_tendsto _ (rightTail_tendsto a (q^2) (norm_sq_lt q hq))).exists_norm_le
  have hp n := hP _ ⟨n,rfl⟩
  have hl n := hL _ ⟨n,rfl⟩
  have hr n := hR _ ⟨n,rfl⟩
  exact ⟨P,L,R,(norm_nonneg _).trans (hp 0),(norm_nonneg _).trans (hl 0),
    (norm_nonneg _).trans (hr 0),hp,hl,hr⟩

/-- The only orbit growth comes from a finite reciprocal block.
The geometric summand estimate is uniform in the summation index. -/
theorem shifted_series_bound (a q : ℂ) (ha : a ≠ 0)
    (hq : ‖q‖<1) (hq0 : q≠0) (N : ℕ)
    (P L R B : ℝ) (hP : 0≤P) (hL : 0≤L) (_hR : 0≤R) (hB : 0≤B)
    (hp : ∀ n,‖oddPrefix q n‖≤P)
    (hl : ∀ n,‖leftTail a (q^2) n‖≤L)
    (hr : ∀ n,‖rightTail a (q^2) n‖≤R)
    (hb : ∀ n,‖Upstream.finiteQPoch (-((q^2)^(n+1)/(a*(q^2)^(2*N)))) (q^2) (2*N)‖≤B) :
    ‖continuedSeries (a*(q^2)^(2*N)) q‖≤(P*L*R/(1-‖q^2‖))*B := by
  have hterm (n : ℕ) : ‖continuedTerm (a*(q^2)^(2*N)) q n‖≤(P*L*R*B)*‖q^2‖^n := by
    unfold continuedTerm
    rw [Entry_6_3_11_Remainder.leftTail_even_shift,
      Entry_6_3_11_Remainder.rightTail_even_shift a (q^2) ha (norm_sq_lt q hq) (pow_ne_zero _ hq0)]
    simp only [norm_mul,norm_pow]
    calc
      _ ≤ ((P*(‖q‖^2)^n)*L)*(B*R) := by
        gcongr
        · exact hp n
        · exact hl (n+2*N)
        · exact hb n
        · exact hr n
      _ = _ := by ring
  have h2 := norm_sq_lt q hq
  have hs := continuedTerm_summable (a*(q^2)^(2*N)) q hq
  have hg := (summable_geometric_of_lt_one (norm_nonneg (q^2)) h2).mul_left (P*L*R*B)
  calc
    ‖continuedSeries (a*(q^2)^(2*N)) q‖≤∑' n,‖continuedTerm (a*(q^2)^(2*N)) q n‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' n : ℕ,(P*L*R*B)*‖q^2‖^n := hs.norm.tsum_le_tsum hterm hg
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one (norm_nonneg (q^2)) h2]; ring

/-- Exact cancellation of the reciprocal block's quadratic scalar growth. -/
private theorem gaussian_normalization (A r B : ℝ) (hr : r≠0) (N : ℕ) :
    A^(6*N)*r^(12*N^2)*(B^(2*N)*r⁻¹^(4*N^2))=(A^6*B^2)^N*r^(8*N^2) := by
  have he : 12*N^2=8*N^2+4*N^2 := by ring
  have hi : r^(4*N^2)*r⁻¹^(4*N^2)=1 := by rw [← mul_pow,mul_inv_cancel₀ hr,one_pow]
  rw [he,pow_add,mul_pow,← pow_mul,← pow_mul]
  calc
    _ = (A^6)^N*(B^2)^N*r^(8*N^2)*(r^(4*N^2)*r⁻¹^(4*N^2)) := by
      simp only [pow_mul]
      ring
    _ = _ := by rw [hi]; simp only [pow_mul,mul_one]

/-- A single exponential-Gaussian majorant controls the actual moving remainder. -/
theorem remainder_bound (a q : ℂ) (ha : a≠0) (hq : ‖q‖<1) (hq0 : q≠0) :
    ∃ C : ℝ,0≤C ∧ ∀ N : ℕ,
      ‖weight a q (2*N)*continuedSeries (a*(q^2)^(2*N)) q‖≤
        C*(‖a‖^6*((1+‖a‖)*‖a‖⁻¹)^2)^N*‖q‖^(8*N^2) := by
  obtain ⟨P,L,R,hP,hL,hR,hp,hl,hr⟩ := exists_factor_bounds a q hq
  let C := P*L*R/(1-‖q^2‖)
  have hC : 0≤C := div_nonneg (mul_nonneg (mul_nonneg hP hL) hR) (sub_nonneg.mpr (norm_sq_lt q hq).le)
  refine ⟨C,hC,?_⟩
  intro N
  let B := (1+‖a‖)*‖a‖⁻¹
  have hB : 0≤B := by dsimp [B]; positivity
  have hb := Entry_6_6_1_Reversal.reciprocal_block_norm_bound a (q^2) ha (pow_ne_zero _ hq0) (norm_sq_lt q hq) N
  have hg := shifted_series_bound a q ha hq hq0 N P L R
    (B^(2*N)*‖q^2‖⁻¹^(2*N^2)) hP hL hR (by positivity) hp hl hr hb
  have he : ‖q^2‖⁻¹^(2*N^2)=‖q‖⁻¹^(4*N^2) := by
    rw [norm_pow,← inv_pow,← pow_mul]
    congr 1
    ring
  rw [he] at hg
  calc
    _ = ‖a‖^(6*N)*‖q‖^(12*N^2)*‖continuedSeries (a*(q^2)^(2*N)) q‖ := by
      simp only [weight,norm_mul,norm_pow]
      congr 2 <;> ring
    _ ≤ ‖a‖^(6*N)*‖q‖^(12*N^2)*(C*(B^(2*N)*‖q‖⁻¹^(4*N^2))) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = C*(‖a‖^6*B^2)^N*‖q‖^(8*N^2) := by
      calc
        _ = C*(‖a‖^(6*N)*‖q‖^(12*N^2)*(B^(2*N)*‖q‖⁻¹^(4*N^2))) := by ring
        _ = _ := by rw [gaussian_normalization _ _ _ (norm_ne_zero_iff.mpr hq0)]; ring

/-- Even cutoffs are cofinal, and their normalized remainder tends to zero. -/
theorem remainder_tendsto_zero (a q : ℂ) (ha : a≠0) (hq : ‖q‖<1) (hq0 : q≠0) :
    Tendsto (fun N : ℕ => weight a q (2*N)*continuedSeries (a*(q^2)^(2*N)) q) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := remainder_bound a q ha hq hq0
  have hs := (Chapter04.Entry_4_2_1.summable_pow_mul_square
    (‖a‖^6*((1+‖a‖)*‖a‖⁻¹)^2) q (by positivity) hq).mul_left C
  have ht := hs.tendsto_atTop_zero
  have hb (N : ℕ) : ‖weight a q (2*N)*continuedSeries (a*(q^2)^(2*N)) q‖≤
      C*(‖a‖^6*((1+‖a‖)*‖a‖⁻¹)^2)^N*‖q‖^(N^2) := by
    apply (hbound N).trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith : N^2≤8*N^2)) (by positivity)
  apply squeeze_zero_norm hb
  simpa only [norm_pow,mul_assoc] using ht

end RNotes.PartII.Chapter06.Entry_6_3_15_Remainder


