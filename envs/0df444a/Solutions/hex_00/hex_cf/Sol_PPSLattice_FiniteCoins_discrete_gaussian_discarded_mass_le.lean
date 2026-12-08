-- Prove2me | solution 1 for PPSLattice.FiniteCoins.discrete_gaussian_discarded_mass_le
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T22:28:00.151801+00:00
-- url     : https://prove2.me/submissions/c7b87d92-b099-4f91-a873-0a916f5a955b

import Definitions.hex_58.hex_31.Def_PPSLattice_dGauss

set_option autoImplicit false

namespace PPSLattice.FiniteCoins

private noncomputable def dyadicTail (k n : ℕ) : ℝ := if k ≤ n then (1 / 2 : ℝ) ^ n else 0

private theorem dyadicTail_summable (k : ℕ) : Summable (dyadicTail k) := by
  refine Summable.of_nonneg_of_le (f := fun n : ℕ => (1 / 2 : ℝ) ^ n)
    (fun n => by unfold dyadicTail; split <;> positivity) (fun n => ?_) ?_
  · unfold dyadicTail
    split
    · exact le_rfl
    · positivity
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem dyadicTail_sum (k : ℕ) : (∑' n : ℕ, dyadicTail k n) = 2 * (1 / 2 : ℝ) ^ k := by
  have h := (dyadicTail_summable k).sum_add_tsum_nat_add k
  have hf : (∑ n ∈ Finset.range k, dyadicTail k n) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [dyadicTail, Nat.not_le_of_gt (Finset.mem_range.mp hn)]
  have hShift (n : ℕ) : dyadicTail k (n + k) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ n := by
    simp [dyadicTail, pow_add, mul_comm]
  rw [hf, zero_add] at h
  rw [← h, tsum_congr hShift, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring_nf

private theorem gaussian_weight_le_dyadic (σ : ℝ) (hσ : 0 < σ) (x : ℤ)
    (hx : 2 * σ ^ 2 ≤ (x.natAbs : ℝ)) : gaussW σ x ≤ (1 / 2 : ℝ) ^ x.natAbs := by
  have hs : 0 < 2 * σ ^ 2 := by positivity
  have hcast : ((x : ℝ) ^ 2) = (x.natAbs : ℝ) ^ 2 := by
    cases x <;> simp [Int.cast_negSucc, neg_add_rev] <;> ring
  have hrow : -((x : ℝ) ^ 2) / (2 * σ ^ 2) ≤ -(x.natAbs : ℝ) := by
    apply (div_le_iff₀ hs).mpr
    rw [hcast]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (show (0 : ℝ) ≤ x.natAbs by positivity)]
  calc
    gaussW σ x ≤ Real.exp (-(x.natAbs : ℝ)) := Real.exp_le_exp.mpr hrow
    _ = (Real.exp (-1)) ^ x.natAbs := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (1 / 2 : ℝ) ^ x.natAbs := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le _ _
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le

/-- The Gaussian mass outside a symmetric cutoff is exponentially small once the cutoff
is larger than twice the squared width. The comparison is to two geometric tails. -/
theorem gaussian_discarded_weight_le (σ : ℝ) (hσ : 0 < σ) (k : ℕ)
    (hk : 2 * σ ^ 2 ≤ (k : ℝ)) :
    (∑' x : ℤ, if k ≤ x.natAbs then gaussW σ x else 0) ≤ 4 * (1 / 2 : ℝ) ^ k := by
  let w (x : ℤ) := if k ≤ x.natAbs then gaussW σ x else 0
  have hw : Summable w := by
    refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) (gaussW_summable σ hσ)
    · dsimp only [w]
      split
      · exact (Real.exp_pos _).le
      · exact le_rfl
    · dsimp only [w]
      split
      · exact le_rfl
      · exact (Real.exp_pos _).le
  have hmajor (x : ℤ) : w x ≤ dyadicTail k x.natAbs := by
    unfold w dyadicTail
    split
    · rename_i hx
      exact gaussian_weight_le_dyadic σ hσ x (hk.trans (by exact_mod_cast hx))
    · rfl
  have hp : Summable (fun n : ℕ => w (n : ℤ)) := hw.comp_injective Nat.cast_injective
  have hn : Summable (fun n : ℕ => w (-(n + 1 : ℤ))) := by
    apply hw.comp_injective
    intro a b ab
    exact Int.negSucc.inj (by simpa using ab)
  rw [tsum_of_nat_of_neg_add_one hp hn]
  have hPlus : (∑' n : ℕ, w (n : ℤ)) ≤ 2 * (1 / 2 : ℝ) ^ k := by
    rw [← dyadicTail_sum]
    exact hp.tsum_le_tsum (fun n => hmajor n) (dyadicTail_summable k)
  have hMinus : (∑' n : ℕ, w (-(n + 1 : ℤ))) ≤ 2 * (1 / 2 : ℝ) ^ k := by
    have ha : (∑' n : ℕ, w (-(n + 1 : ℤ))) ≤ ∑' n : ℕ, dyadicTail k (n + 1) := by
      apply hn.tsum_le_tsum _ ((summable_nat_add_iff 1).mpr (dyadicTail_summable k))
      intro n
      change w (-((n + 1 : ℕ) : ℤ)) ≤ dyadicTail k (n + 1)
      simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hmajor (-((n + 1 : ℕ) : ℤ))
    have hh := (dyadicTail_summable k).sum_add_tsum_nat_add 1
    have hz : 0 ≤ dyadicTail k 0 := by unfold dyadicTail; split <;> positivity
    simp only [Finset.sum_range_one] at hh
    rw [dyadicTail_sum] at hh
    linarith
  linarith


end PPSLattice.FiniteCoins

set_option autoImplicit false

namespace PPSLattice.FiniteCoins

/-- The normalized exact discrete Gaussian loses at most `4 · (1/2)^k` of its probability
mass when discarding every integer of magnitude at least `k`, for `k ≥ 2 σ²`. -/
theorem _root_.solution (σ : ℝ) (hσ : 0 < σ) (k : ℕ)
    (hk : 2 * σ ^ 2 ≤ (k : ℝ)) :
    (((dGauss σ).map fun z : ℤ => decide (k ≤ z.natAbs)) true).toReal ≤ 4 * (1 / 2 : ℝ) ^ k := by
  let tail (z : ℤ) := if k ≤ z.natAbs then gaussW σ z else 0
  have hs : Summable tail := by
    refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_) (gaussW_summable σ hσ)
    · dsimp only [tail]
      split
      · exact (Real.exp_pos _).le
      · exact le_rfl
    · dsimp only [tail]
      split
      · exact le_rfl
      · exact (Real.exp_pos _).le
  have tail_nonneg (z : ℤ) : 0 ≤ tail z := by
    dsimp only [tail]
    split
    · exact (Real.exp_pos _).le
    · exact le_rfl
  have hZ : 1 ≤ ∑' z : ℤ, ENNReal.ofReal (gaussW σ z) := by
    have h := ENNReal.le_tsum (f := fun x : ℤ => ENNReal.ofReal (gaussW σ x)) 0
    simpa [gaussW] using h
  have hInv := ENNReal.inv_le_one.mpr hZ
  have hupper (z : ℤ) : (dGauss σ) z ≤ ENNReal.ofReal (gaussW σ z) := by
    unfold dGauss
    rw [dif_pos hσ, PMF.normalize_apply]
    calc
      _ ≤ ENNReal.ofReal (gaussW σ z) * 1 := by gcongr
      _ = _ := mul_one _
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  rw [PMF.map_apply]
  calc
    _ ≤ ∑' z : ℤ, ENNReal.ofReal (tail z) := by
      apply ENNReal.tsum_le_tsum
      intro z
      by_cases hz : k ≤ z.natAbs
      · simp only [hz, decide_true, ite_true, tail]
        exact hupper z
      · simp [hz]
    _ = ENNReal.ofReal (∑' z : ℤ, tail z) := (ENNReal.ofReal_tsum_of_nonneg tail_nonneg hs).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (gaussian_discarded_weight_le σ hσ k hk)


end PPSLattice.FiniteCoins

#print axioms solution
