-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_6_3_expansion
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-08T22:41:49.422975+00:00
-- url     : https://prove2.me/submissions/df245192-fefd-4d50-83bf-b8514b18d7ae

import Definitions.hex_05.hex_96.Def_RamanujanLostNotebook_PartI_ch06_ch6ApproxF
import Definitions.hex_c7.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6FExpansion
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_6_3_expansion`

Title: Displayed expansion of the algebraic approximation.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.6.3, p. 167, eq. (6.6.8).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

private def e663poly (t : ℝ) : List ℝ → ℝ
  | [] => 0
  | c :: cs => c + t * e663poly t cs

private lemma e663bound (t : ℝ) (ht : |t| ≤ 1) (cs : List ℝ) :
    |e663poly t cs| ≤ (cs.map abs).sum := by
  induction cs with
  | nil => simp [e663poly]
  | cons c cs ih =>
    simp only [e663poly, List.map_cons, List.sum_cons]
    calc
      |c + t * e663poly t cs| ≤ |c| + |t * e663poly t cs| := abs_add_le _ _
      _ = |c| + |t| * |e663poly t cs| := by rw [abs_mul]
      _ ≤ |c| + 1 * (cs.map abs).sum := by
        gcongr
      _ = _ := by ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
set_option maxHeartbeats 4000000 in
theorem solution  :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ a : ℝ, A ≤ a →
      |ch6ApproxF a - ch6FExpansion a| ≤ C / a ^ 12 := by
  refine ⟨1000000, 10^12, by norm_num, by norm_num, ?_⟩
  intro a ha
  have ha0 : 0 < a := by linarith
  have han : a ≠ 0 := ne_of_gt ha0
  let t : ℝ := 1 / a
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have ht1 : t ≤ 1 / 1000000 := by
    dsimp [t]
    apply (div_le_iff₀ ha0).2
    linarith
  have htabs : |t| ≤ 1 := by
    rw [abs_of_pos ht]
    linarith

  let s : ℝ := Real.sqrt (1 + 6 * t + 5 * t ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 + 6 * t + 5 * t ^ 2 := by
    apply Real.sq_sqrt
    positivity
  have hslo : 1 ≤ s := by
    nlinarith [sq_nonneg t]
  let u : ℝ := 1 - t + s
  have hu : 1 ≤ u := by
    dsimp [u]
    linarith
  have hu0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hu)

  let P : ℝ := e663poly t
    [0, 1, -1, 2, -6, 21, -79, 311, -1265, 5275, -22431, 96900]
  have hPform :
      P = t * (1 - t) +
        2 * t ^ 3 * (1 - 3 * t) +
        t ^ 5 * (21 - 79 * t) +
        t ^ 7 * (311 - 1265 * t) +
        t ^ 9 * (5275 - 22431 * t) +
        96900 * t ^ 11 := by
    dsimp [P, e663poly]
    ring
  have h1 : 0 ≤ 1 - t := by linarith
  have h2 : 0 ≤ 1 - 3 * t := by linarith
  have h3 : 0 ≤ 21 - 79 * t := by linarith
  have h4 : 0 ≤ 311 - 1265 * t := by linarith
  have h5 : 0 ≤ 5275 - 22431 * t := by linarith
  have hP0 : 0 ≤ P := by
    have hA : 0 ≤ t * (1 - t) := mul_nonneg ht.le h1
    have hB : 0 ≤ 2 * t ^ 3 * (1 - 3 * t) :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ht.le _)) h2
    have hC : 0 ≤ t ^ 5 * (21 - 79 * t) :=
      mul_nonneg (pow_nonneg ht.le _) h3
    have hD : 0 ≤ t ^ 7 * (311 - 1265 * t) :=
      mul_nonneg (pow_nonneg ht.le _) h4
    have hE : 0 ≤ t ^ 9 * (5275 - 22431 * t) :=
      mul_nonneg (pow_nonneg ht.le _) h5
    have hF : 0 ≤ 96900 * t ^ 11 :=
      mul_nonneg (by norm_num) (pow_nonneg ht.le _)
    rw [hPform]
    linarith

  let R : ℝ := e663poly t
    [424068, -603939, 1900734, -6275451, 21265164, -72720891,
      247087678, -818760245, 2569085472, -7168810839, 14432092200,
      9389610000]
  have hres :
      (2 + t) * P ^ 2 + (1 - t) * P - t = t ^ 12 * R := by
    dsimp [P, R, e663poly]
    ring
  have hRb : |R| ≤ (10 : ℝ) ^ 11 := by
    change
      |e663poly t
        [424068, -603939, 1900734, -6275451, 21265164, -72720891,
          247087678, -818760245, 2569085472, -7168810839, 14432092200,
          9389610000]| ≤ (10 : ℝ) ^ 11
    have h := e663bound t htabs
      [424068, -603939, 1900734, -6275451, 21265164, -72720891,
        247087678, -818760245, 2569085472, -7168810839, 14432092200,
        9389610000]
    norm_num at h ⊢
    linarith

  have hsorig : Real.sqrt ((a + 1) * (a + 5)) = a * s := by
    have hsq : (Real.sqrt ((a + 1) * (a + 5))) ^ 2 = (a * s) ^ 2 := by
      rw [Real.sq_sqrt (by positivity : 0 ≤ (a + 1) * (a + 5)), mul_pow, hs2]
      dsimp [t]
      field_simp
      <;> ring
    have hnon : 0 ≤ a * s := by positivity
    nlinarith [Real.sqrt_nonneg ((a + 1) * (a + 5))]

  let f : ℝ := ch6ApproxF a
  have hF : f = 2 * t / u := by
    dsimp [f]
    unfold ch6ApproxF
    rw [hsorig]
    have htu : a * t = 1 := by
      dsimp [t]
      field_simp
    have hden : a - 1 + a * s = a * u := by
      dsimp [u]
      nlinarith
    rw [hden]
    apply (div_eq_div_iff (mul_ne_zero han hu0) hu0).2
    linear_combination -2 * u * htu
  have hf0 : 0 < f := by
    rw [hF]
    positivity
  have huEq : u ^ 2 - 2 * (1 - t) * u - 4 * t * (2 + t) = 0 := by
    dsimp [u]
    nlinarith [hs2]
  have hfquad :
      (2 + t) * f ^ 2 + (1 - t) * f - t = 0 := by
    rw [hF]
    field_simp [hu0]
    linear_combination -t * huEq

  let D : ℝ := (2 + t) * (f + P) + (1 - t)
  have hD : (1 : ℝ) / 2 ≤ D := by
    have hc : 0 ≤ 2 + t := by linarith
    have hfp : 0 ≤ f + P := add_nonneg hf0.le hP0
    have hm : 0 ≤ (2 + t) * (f + P) := mul_nonneg hc hfp
    dsimp [D]
    nlinarith
  have hD0 : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have hfactor : (f - P) * D = -(t ^ 12 * R) := by
    dsimp [D]
    linear_combination hfquad - hres
  have habs : |f - P| * D = t ^ 12 * |R| := by
    rw [← abs_of_nonneg hD0.le, ← abs_mul, hfactor, abs_neg, abs_mul,
      abs_of_nonneg (pow_nonneg ht.le _)]
  have hhalf :
      |f - P| * ((1 : ℝ) / 2) ≤ t ^ 12 * (10 : ℝ) ^ 11 := by
    calc
      _ ≤ |f - P| * D := mul_le_mul_of_nonneg_left hD (abs_nonneg _)
      _ = t ^ 12 * |R| := habs
      _ ≤ t ^ 12 * (10 : ℝ) ^ 11 :=
        mul_le_mul_of_nonneg_left hRb (pow_nonneg ht.le _)
  have hdiff : |f - P| ≤ (10 : ℝ) ^ 12 * t ^ 12 := by
    nlinarith [hhalf, pow_nonneg ht.le 12]

  have hPexp : ch6FExpansion a = P := by
    unfold ch6FExpansion
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    norm_num [Finset.sum_range_zero, P, e663poly, t]
    <;> field_simp
    <;> ring
  change |f - ch6FExpansion a| ≤ (10 : ℝ) ^ 12 / a ^ 12
  rw [hPexp]
  calc
    |f - P| ≤ (10 : ℝ) ^ 12 * t ^ 12 := hdiff
    _ = (10 : ℝ) ^ 12 / a ^ 12 := by
      dsimp [t]
      rw [div_pow]
      ring
