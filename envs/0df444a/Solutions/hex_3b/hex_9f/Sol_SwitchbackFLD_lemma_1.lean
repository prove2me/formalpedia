-- Prove2me | solution 1 for SwitchbackFLD.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:56:10.642463+00:00
-- url     : https://prove2.me/submissions/dc73b4a3-73c9-45a4-85ae-c5b91e8a3796

import Theorems.hex_29.hex_82.Thm_SwitchbackFLD_exists_bounded_optimal_value
open SwitchbackFLD Filter Topology

section
variable {K : ℕ} {q : Fin (K+1) → ℝ} (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1)
include hq hs in
private theorem avg_bound (a b : Fin (K+1) → ℝ) {r : ℝ} (hr : ∀ i, |a i - b i| ≤ r) :
    |(∑ i, q i * a i) - ∑ i, q i * b i| ≤ r := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, |q i * a i - q i * b i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i, q i * r := Finset.sum_le_sum fun i _ => by
      rw [← mul_sub, abs_mul, abs_of_pos (hq i)]
      exact mul_le_mul_of_nonneg_left (hr i) (hq i).le
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]
end

private theorem perpetual_scalar {K : ℕ} (S q : Fin (K+1) → ℝ) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, q i = 1) (γ v : ℝ) (hg : 0 ≤ γ) (hg1 : γ < 1) :
    ∃ w : ℝ, w = γ * ∑ i, q i * max (v - S i) w ∧
      ∀ p : ℝ, w ≤ v-p ↔ p + optionValue S q γ p ≤ v := by
  let f (w : ℝ) := γ * ∑ i, q i * max (v - S i) w
  have lip (x y : ℝ) : |f x - f y| ≤ γ * |x - y| := by
    unfold f
    rw [← mul_sub, abs_mul, abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left (avg_bound hq hs _ _ fun i => by
      simpa [max_comm] using abs_max_sub_max_le_abs x y (v - S i)) hg
  have hf : ContractingWith ⟨γ,hg⟩ f :=
    ⟨hg1, LipschitzWith.of_dist_le_mul fun x y => lip x y⟩
  let w := hf.fixedPoint f
  have hw : f w = w := hf.fixedPoint_isFixedPt
  refine ⟨w, hw.symm, fun p => ?_⟩
  have test : w ≤ v-p ↔ f (v-p) ≤ v-p := by
    have l := lip w (v-p)
    rw [hw] at l
    constructor
    · intro h
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at l
      linarith [neg_le_abs (w - f (v-p)), mul_nonneg (sub_nonneg.mpr hg1.le) (sub_nonneg.mpr h)]
    · intro h
      by_contra! h'
      rw [abs_of_pos (sub_pos.mpr h')] at l
      linarith [le_abs_self (w - f (v-p)), mul_pos (sub_pos.mpr hg1) (sub_pos.mpr h')]
  rw [test]
  have m (i) : max (v-S i) (v-p) = (v-p) + max (p-S i) 0 := by
    rcases le_total (S i) p with h|h <;> simp [max_def] <;> split_ifs <;> linarith
  unfold f optionValue
  simp_rw [m, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul, div_mul_eq_mul_div]
  constructor
  · intro h
    apply (le_sub_iff_add_le').mp
    apply (div_le_iff₀ (sub_pos.mpr hg1)).mpr
    linarith only [h]
  · intro h
    have := (div_le_iff₀ (sub_pos.mpr hg1)).mp ((le_sub_iff_add_le').mpr h)
    linarith only [this]

private theorem continuation_eq {K : ℕ} (S q : Fin (K+1) → ℝ) (hS : ∀ i, 0 ≤ S i)
    (hq : ∀ i, 0 < q i) (hs : ∑ i, q i = 1) (γ v w : ℝ) (hg : 0 ≤ γ) (hg1 : γ < 1)
    (hw : w = γ * ∑ i, q i * max (v - S i) w) (b : PostBelief) {J}
    (hJ : IsOptimalValue S q 0 v γ b J) {n} (h : Hist n) (ongoing : Ongoing h) :
    contValue S q 0 γ b J h = w := by
  obtain ⟨M,hM⟩ := hJ.2.1
  let ext {m : ℕ} (z : Hist m) (i : Fin (K+1)) := Fin.snoc (α := fun _ => Entry) z ((S i).toNNReal,false)
  have cont {m} {z : Hist m} (hz : Ongoing z) : contValue S q 0 γ b J z = γ * ∑ i, q i * J _ (ext z i) := by
    simp [contValue, hz, ext]
  have bound (k : ℕ) : ∀ {m} (z : Hist m), Ongoing z →
      |contValue S q 0 γ b J z - w| ≤ γ^k * (γ*M + |w|) := by
    induction k with
    | zero =>
      intro m z hz
      have eq := avg_bound hq hs (fun i => J _ (ext z i)) (fun _ => 0) (r:=M) (by simpa using fun i => hM _ (ext z i))
      simp only [mul_zero, Finset.sum_const_zero, sub_zero] at eq
      rw [pow_zero, one_mul, cont hz]
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg hg]
      exact mul_le_mul_of_nonneg_left eq hg
    | succ k ih =>
      intro m z hz
      have hz' (i) : Ongoing (ext z i) := by
        intro j
        induction j using Fin.lastCases with
        | last => simp [ext]
        | cast j => simpa [ext] using hz j
      have val (i) : J _ (ext z i) = max (v-S i) (contValue S q 0 γ b J (ext z i)) := by
        simpa [ext, Real.coe_toNNReal _ (hS i)] using hJ.2.2 m (ext z i)
      rw [cont hz, hw, ← mul_sub, abs_mul, abs_of_nonneg hg]
      -- restore the scalar fixed point inside the summands
      rw [← hw]
      calc
        _ ≤ γ * (γ^k * (γ*M + |w|)) := by
          apply mul_le_mul_of_nonneg_left _ hg
          apply avg_bound hq hs
          intro i
          rw [val]
          exact (by simpa only [max_comm (v-S i)] using
            abs_max_sub_max_le_abs (contValue S q 0 γ b J (ext z i)) w (v-S i) : 
            |max (v-S i) (contValue S q 0 γ b J (ext z i)) - max (v-S i) w| ≤ _).trans (ih _ (hz' i))
        _ = _ := by ring
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hg hg1).mul_const (γ*M+|w|)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds lim (fun k => bound k h ongoing)) (abs_nonneg _)))

theorem solution {K : ℕ} (S q : Fin (K + 1) → ℝ) (hS : ∀ i, 0 ≤ S i) (hSanti : StrictAnti S)
    (hq : ∀ i, 0 < q i) (hqsum : ∑ i, q i = 1) (v γ : ℝ) (hv : 0 ≤ v) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (b : PostBelief) {n : ℕ} (ι : Fin (n + 1) → Fin (K + 1)) :
    Buys S q 0 v γ b (expHist S ι) ↔
      S (ι (Fin.last n)) + optionValue S q γ (S (ι (Fin.last n))) ≤ v  := by
  obtain ⟨w, hw, test⟩ := perpetual_scalar S q hq hqsum γ v hγ0 hγ1
  rw [← test]
  have price : ((expHist S ι (Fin.last n)).1 : ℝ) = S (ι (Fin.last n)) := Real.coe_toNNReal _ (hS _)
  constructor
  · rintro ⟨J,hJ,hbuy⟩
    rwa [continuation_eq S q hS hq hqsum γ v w hγ0 hγ1 hw b hJ _ (fun _ => rfl), price] at hbuy
  · intro h
    obtain ⟨J,hJ,_⟩ := exists_bounded_optimal_value S q (fun i => (hq i).le) hqsum 0 v γ ⟨le_rfl,zero_le_one⟩ hv ⟨hγ0,hγ1.le⟩ b
    exact ⟨J,hJ, by rwa [continuation_eq S q hS hq hqsum γ v w hγ0 hγ1 hw b hJ _ (fun _ => rfl), price]⟩
