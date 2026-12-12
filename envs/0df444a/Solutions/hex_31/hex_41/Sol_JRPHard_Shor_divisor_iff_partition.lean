-- Prove2me | solution 1 for JRPHard.Shor.divisor_iff_partition
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T23:05:49.66275+00:00
-- url     : https://prove2.me/submissions/238dbba6-d4df-4ed4-ac65-fa1209c65c4f

import Definitions.hex_f5.hex_ca.Def_JRPHard_Shor_Setting

open Finset JRPHard.Shor

private theorem exists_subproduct_eq_of_dvd {ι : Type*} [DecidableEq ι]
    (p : ι → ℕ) (hp : ∀ i, (p i).Prime) (s : Finset ι) (d : ℕ)
    (hd : d ∣ ∏ i ∈ s, p i) : ∃ t ⊆ s, d = ∏ i ∈ t, p i := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
      refine ⟨∅, empty_subset _, ?_⟩
      simpa using Nat.dvd_one.mp (by simpa using hd)
  | @insert i s hi ih =>
      rw [prod_insert hi] at hd
      obtain ⟨c, hc⟩ := hd
      have hpdc : p i ∣ d * c := hc ▸ dvd_mul_right (p i) (∏ j ∈ s, p j)
      rcases (hp i).dvd_mul.mp hpdc with hpd | hpc
      · obtain ⟨d', rfl⟩ := hpd
        have hrest : (∏ j ∈ s, p j) = d' * c :=
          mul_left_cancel₀ (hp i).ne_zero (by simpa only [mul_assoc] using hc)
        obtain ⟨t, hts, ht⟩ := ih d' ⟨c, hrest⟩
        have hit : i ∉ t := fun h => hi (hts h)
        refine ⟨insert i t, insert_subset_insert i hts, ?_⟩
        rw [prod_insert hit, ht]
      · obtain ⟨c', rfl⟩ := hpc
        have hc' : p i * (∏ j ∈ s, p j) = p i * (d * c') := by
          simpa only [mul_left_comm] using hc
        have hrest := mul_left_cancel₀ (hp i).ne_zero hc'
        obtain ⟨t, hts, ht⟩ := ih d ⟨c', hrest⟩
        exact ⟨t, hts.trans (subset_insert i s), ht⟩

theorem solution (n B : ℕ) (hn : 0 < n) (hB : 1 ≤ B)
    (a : Fin n → ℕ) (_ha : ∀ i, 2 ^ B ≤ a i ∧ a i < 2 ^ (B + 1))
    (heven : Even (∑ i, a i)) (p : Fin n → ℕ)
    (hp : ∀ i, (p i).Prime)
    (hwindow : ∀ i, (2 : ℝ) ^ (expo B a i) *
          (2 : ℝ) ^ (-(scale B / (2 * (n : ℝ)))) < (p i : ℝ) ∧
        (p i : ℝ) < (2 : ℝ) ^ (expo B a i) *
          (2 : ℝ) ^ (scale B / (2 * (n : ℝ)))) :
    (∃ d : ℕ, d ∣ ∏ i, p i ∧ lowL B a ≤ (d : ℝ) ∧
      (d : ℝ) ≤ highU B a) ↔ PartitionYes a := by
  have hscale : 0 < scale B := by
    unfold scale
    have : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    positivity
  have hnReal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hbase : (1 : ℝ) < 2 := by norm_num
  have htwo : (0 : ℝ) < 2 := by norm_num
  let ε := scale B / (2 * (n : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  -- A subproduct's exponent differs from the scaled subset sum by less than half a unit.
  have window (s : Finset (Fin n)) :
      (2 : ℝ) ^ (scale B * (((∑ i ∈ s, a i : ℕ) : ℝ) - 1 / 2)) <
          ((∏ i ∈ s, p i : ℕ) : ℝ) ∧
        ((∏ i ∈ s, p i : ℕ) : ℝ) <
          (2 : ℝ) ^ (scale B * (((∑ i ∈ s, a i : ℕ) : ℝ) + 1 / 2)) := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp only [sum_empty, Nat.cast_zero, prod_empty, Nat.cast_one, zero_sub, zero_add]
      constructor
      · rw [← Real.rpow_zero (2 : ℝ), Real.rpow_lt_rpow_left_iff hbase]
        linarith
      · rw [← Real.rpow_zero (2 : ℝ), Real.rpow_lt_rpow_left_iff hbase]
        linarith
    have hsCard : (s.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show s.card ≤ n by simpa using card_le_card (subset_univ s))
    have hspread : (s.card : ℝ) * ε ≤ scale B / 2 := by
      calc
        (s.card : ℝ) * ε ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_right hsCard hε.le
        _ = scale B / 2 := by dsimp [ε]; field_simp
    have hsum : ∑ i ∈ s, expo B a i = scale B * ((∑ i ∈ s, a i : ℕ) : ℝ) := by
      simp only [expo, ← mul_sum, Nat.cast_sum]
    have hlo : (2 : ℝ) ^ (∑ i ∈ s, (expo B a i - ε)) < ∏ i ∈ s, (p i : ℝ) := by
      rw [Real.rpow_sum_of_pos htwo]
      refine prod_lt_prod_of_nonempty (fun i _ => Real.rpow_pos_of_pos htwo _) (fun i _ => ?_) hs
      rw [sub_eq_add_neg, Real.rpow_add htwo]
      exact (hwindow i).1
    have hhi : (∏ i ∈ s, (p i : ℝ)) < (2 : ℝ) ^ (∑ i ∈ s, (expo B a i + ε)) := by
      rw [Real.rpow_sum_of_pos htwo]
      refine prod_lt_prod_of_nonempty (fun i _ => ?_) (fun i _ => ?_) hs
      · exact_mod_cast (hp i).pos
      · rw [Real.rpow_add htwo]
        exact (hwindow i).2
    simp only [Nat.cast_prod]
    constructor
    · refine (Real.rpow_le_rpow_of_exponent_le hbase.le ?_).trans_lt hlo
      rw [sum_sub_distrib, hsum, sum_const, nsmul_eq_mul]
      linarith
    · refine hhi.trans_le (Real.rpow_le_rpow_of_exponent_le hbase.le ?_)
      rw [sum_add_distrib, hsum, sum_const, nsmul_eq_mul]
      linarith
  obtain ⟨m, hm⟩ := heven
  have hhalf : halfSum a = (m : ℝ) := by
    unfold halfSum
    rw [hm, Nat.cast_add]
    ring
  constructor
  · rintro ⟨d, hd, hdl, hdu⟩
    obtain ⟨s, _, rfl⟩ := exists_subproduct_eq_of_dvd p hp univ d hd
    have h₁ := (Real.rpow_lt_rpow_left_iff hbase).mp (hdl.trans_lt (window s).2)
    have h₂ := (Real.rpow_lt_rpow_left_iff hbase).mp ((window s).1.trans_le hdu)
    rw [hhalf] at h₁ h₂
    have h₁' := (mul_lt_mul_iff_of_pos_left hscale).mp h₁
    have h₂' := (mul_lt_mul_iff_of_pos_left hscale).mp h₂
    have hleft : m < (∑ i ∈ s, a i) + 1 := by
      exact_mod_cast (show (m : ℝ) < ((∑ i ∈ s, a i : ℕ) : ℝ) + 1 by linarith)
    have hright : (∑ i ∈ s, a i) < m + 1 := by
      exact_mod_cast (show ((∑ i ∈ s, a i : ℕ) : ℝ) < (m : ℝ) + 1 by linarith)
    refine ⟨s, ?_⟩
    omega
  · rintro ⟨s, hs⟩
    have hsEq : ∑ i ∈ s, a i = m := by omega
    have hw := window s
    rw [hsEq, ← hhalf] at hw
    exact ⟨∏ i ∈ s, p i, prod_dvd_prod_of_subset s univ p (subset_univ s), hw.1.le, hw.2.le⟩
