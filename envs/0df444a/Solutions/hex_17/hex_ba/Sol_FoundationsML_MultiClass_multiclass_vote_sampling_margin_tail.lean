-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_vote_sampling_margin_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:08:40.356936+00:00
-- url     : https://prove2.me/submissions/25ce5625-dc3e-4bdf-be7d-5f30e7072dc6

import Mathlib
import Theorems.hex_71.hex_75.Thm_MohriFoML_OnlineToBatch_hoeffding_lemma

open MeasureTheory

namespace BTMAux

theorem hoeff_fin {ι : Type*} (s : Finset ι) (q : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hs : ∑ i ∈ s, q i = 1) (Z : ι → ℝ) (lo hi : ℝ) (hlh : lo < hi)
    (hZ : ∀ i ∈ s, lo ≤ Z i ∧ Z i ≤ hi) (hmean : ∑ i ∈ s, q i * Z i = 0) (t : ℝ) (ht : 0 < t) :
    ∑ i ∈ s, q i * Real.exp (t * Z i) ≤ Real.exp (t ^ 2 * (hi - lo) ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace s := ⊤
  have hsum : ∑ i : s, ENNReal.ofReal (q i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun (i : s) _ => hq i i.2)]
    rw [Finset.sum_coe_sort s (fun i => q i), hs, ENNReal.ofReal_one]
  let μ : Measure s := (PMF.ofFintype (fun i : s => ENNReal.ofReal (q i)) hsum).toMeasure
  have hint : ∀ g : ι → ℝ, ∫ i, g (i : ι) ∂μ = ∑ i ∈ s, q i * g i := by
    intro g
    rw [integral_fintype]
    swap; · exact Integrable.of_finite
    rw [← Finset.sum_coe_sort s (fun i => q i * g i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 1
    simp only [μ, Measure.real]
    rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSpace.measurableSet_top),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq i i.2)]
  have hH := MohriFoML.OnlineToBatch.hoeffding_lemma (μ := μ) (fun i : s => Z i) lo hi
    (measurable_from_top) (by rw [hint Z]; simpa using hmean) hlh (fun i => hZ i i.2) t ht
  rw [hint (fun i => Real.exp (t * Z i))] at hH
  exact hH


lemma sum_prod_pow {J : Type*} [Fintype J] (N : ℕ) (φ : J → ℝ) :
    ∑ g : Fin N → J, ∏ k, φ (g k) = (∑ j, φ j) ^ N := by
  rw [Finset.sum_pow', Fintype.piFinset_univ]

/-- one-sided Hoeffding tail for an average of `N` i.i.d. draws from a finite distribution -/
lemma tail {J : Type*} [Fintype J] (N : ℕ) (α : J → ℝ) (hα0 : ∀ j, 0 ≤ α j)
    (hα1 : ∑ j, α j = 1) (Z : J → ℝ) (lo : ℝ) (hZ : ∀ j, lo ≤ Z j ∧ Z j ≤ lo + 2)
    (hmean : ∑ j, α j * Z j = 0) (ε : ℝ) (hε : 0 < ε) :
    ∑ g : Fin N → J, (∏ k, α (g k)) * (if N * ε < ∑ k, Z (g k) then (1 : ℝ) else 0) ≤
      Real.exp (-(N * ε ^ 2 / 2)) := by
  have hH := hoeff_fin (Finset.univ : Finset J) α (fun j _ => hα0 j) hα1 Z lo (lo + 2)
    (by linarith) (fun j _ => hZ j) hmean ε hε
  have hH' : ∑ j, α j * Real.exp (ε * Z j) ≤ Real.exp (ε ^ 2 / 2) := by
    convert hH using 2; ring
  have hind : ∀ g : Fin N → J, (if N * ε < ∑ k, Z (g k) then (1 : ℝ) else 0) ≤
      Real.exp (ε * (∑ k, Z (g k) - N * ε)) := by
    intro g
    split_ifs with h
    · rw [← Real.exp_zero]; apply Real.exp_le_exp.2
      exact mul_nonneg hε.le (by linarith)
    · exact (Real.exp_pos _).le
  calc ∑ g : Fin N → J, (∏ k, α (g k)) * (if N * ε < ∑ k, Z (g k) then (1 : ℝ) else 0)
      ≤ ∑ g : Fin N → J, (∏ k, α (g k)) * Real.exp (ε * (∑ k, Z (g k) - N * ε)) :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hind g)
          (Finset.prod_nonneg fun k _ => hα0 _)
    _ = Real.exp (-(N * ε ^ 2)) * ∑ g : Fin N → J, ∏ k, (α (g k) * Real.exp (ε * Z (g k))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.prod_mul_distrib, ← Real.exp_sum]
        rw [show ε * (∑ k, Z (g k) - N * ε) = ∑ k, ε * Z (g k) + -(N * ε ^ 2) by
          rw [← Finset.mul_sum]; ring, Real.exp_add]
        ring
    _ = Real.exp (-(N * ε ^ 2)) * (∑ j, α j * Real.exp (ε * Z j)) ^ N := by
        rw [sum_prod_pow N (fun j => α j * Real.exp (ε * Z j))]
    _ ≤ Real.exp (-(N * ε ^ 2)) * Real.exp (ε ^ 2 / 2) ^ N := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ =>
          mul_nonneg (hα0 j) (Real.exp_pos _).le) hH' N
    _ = Real.exp (-(N * ε ^ 2 / 2)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

end BTMAux

open BTMAux Finset in
theorem solution {J L : Type*} [Fintype J] [Fintype L] [DecidableEq L] [Nontrivial L]
    (N : ℕ) (hN : 0 < N) (a : J → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∑ j, a j = 1)
    (h : J → L → ℝ) (hh : ∀ j l, h j l = 0 ∨ h j l = 1) (y : L) (θ : ℝ) (hθ : 0 < θ)
    (hf : (∑ j, a j * h j y) - (univ.erase y).sup' univ_nontrivial.erase_nonempty
      (fun l => ∑ j, a j * h j l) ≤ 0) :
    ∑ v : Fin N → J, (∏ i, a (v i)) *
      (if θ / 2 < (1 / (N : ℝ)) * ∑ i, h (v i) y - (univ.erase y).sup'
          univ_nontrivial.erase_nonempty (fun l => (1 / (N : ℝ)) * ∑ i, h (v i) l)
        then (1 : ℝ) else 0) ≤ Real.exp (-(N * θ ^ 2 / 8)) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨y', hy', hsup⟩ := exists_mem_eq_sup' (univ_nontrivial.erase_nonempty (a := y))
    (fun l => ∑ j, a j * h j l)
  rw [hsup] at hf
  set μ := ∑ j, a j * (h j y - h j y') with hμ
  have hμ0 : μ ≤ 0 := by
    have : μ = ∑ j, a j * h j y - ∑ j, a j * h j y' := by
      rw [hμ, ← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    linarith
  set Z : J → ℝ := fun j => h j y - h j y' - μ with hZ
  have hZr : ∀ j, (-1 - μ) ≤ Z j ∧ Z j ≤ (-1 - μ) + 2 := by
    intro j
    rcases hh j y with e1 | e1 <;> rcases hh j y' with e2 | e2 <;>
      simp only [hZ, e1, e2] <;> constructor <;> linarith
  have hmean : ∑ j, a j * Z j = 0 := by
    have : ∀ j, a j * Z j = a j * (h j y - h j y') - μ * a j := fun j => by simp only [hZ]; ring
    simp only [this, sum_sub_distrib, ← mul_sum, ha1, mul_one]
    rw [← hμ]; ring
  have htail := tail N a ha0 ha1 Z (-1 - μ) hZr hmean (θ / 2) (by positivity)
  refine le_trans ?_ (htail.trans (le_of_eq ?_))
  · refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => ha0 _)
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso
      apply h2
      have hle := le_sup' (fun l => (1 / (N : ℝ)) * ∑ i, h (v i) l) hy'
      have hsumZ : ∑ i, Z (v i) = ∑ i, (h (v i) y - h (v i) y') - N * μ := by
        simp only [hZ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsumZ]
      have hdiff : (1 / (N : ℝ)) * ∑ i, h (v i) y - (1 / (N : ℝ)) * ∑ i, h (v i) y' =
          (1 / (N : ℝ)) * ∑ i, (h (v i) y - h (v i) y') := by
        rw [sum_sub_distrib]; ring
      have h3 : θ / 2 < (1 / (N : ℝ)) * ∑ i, (h (v i) y - h (v i) y') := by
        linarith
      have h4 : N * (θ / 2) < ∑ i, (h (v i) y - h (v i) y') := by
        have := mul_lt_mul_of_pos_left h3 hNR
        rw [← mul_assoc, mul_one_div_cancel hNR.ne', one_mul] at this
        exact this
      nlinarith
    · exact zero_le_one
    · exact le_rfl
  · ring_nf
