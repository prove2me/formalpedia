-- Prove2me | solution 1 for N4Code.class1_psi_nonneg_c3zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:12:44.576246+00:00
-- url     : https://prove2.me/submissions/64ea438a-1db6-466a-8191-a21a6ab911ff

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_16.hex_86.Thm_N4Code_class1_alpha5_eq_zero_of_ne_threshold
import Theorems.hex_92.hex_5a.Thm_N4Code_class1_alpha3_cum_ge_alpha5_threshold

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) (hd : 1 ≤ d)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 0)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n) (hodd1 : Odd (count C 1)) :
    Psi C t d ≥ 0 := by
  by_cases hlow : d ≤ (n - 1) / 2
  · unfold Psi
    have hsum5 : (∑ i ∈ Finset.Icc 0 (d - 1), alpha5 C t i) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hile : i ≤ d - 1 := (Finset.mem_Icc.mp hi).2
      have hne : i ≠ (n - 1) / 2 := by omega
      exact class1_alpha5_eq_zero_of_ne_threshold C t i htypes hcol h3 htotal hne
    have h5z : (∑ i ∈ Finset.Icc 0 (d - 1), (alpha5 C t i : ℤ)) = 0 := by
      exact_mod_cast hsum5
    rw [h5z]
    simp
    exact_mod_cast (Nat.zero_le (∑ i ∈ Finset.Icc 1 d, alpha3 C t i))
  · have hnodd : Odd n := by
      rcases hodd1 with ⟨a, ha⟩
      have hc3e : Even (count C 3) := by rw [h3]; exact ⟨0, rfl⟩
      have hc5e : Even (count C 5) := hpar53.2 hc3e
      have hc6e : Even (count C 6) := hpar36.1 hc3e
      rcases hc5e with ⟨b, hb⟩
      rcases hc6e with ⟨c, hc⟩
      refine ⟨a + b + c, ?_⟩
      have hsum : count C 1 + count C 3 + count C 5 + count C 6 = n := by
        calc
          count C 1 + count C 3 + count C 5 + count C 6
              = ∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), count C i := by
                simp [Finset.sum_insert]
                omega
          _ = n := htotal
      rw [ha, h3, hb, hc] at hsum
      omega
    rcases hnodd with ⟨k, hk⟩
    have hdiv : (n + 1) / 2 = (n - 1) / 2 + 1 := by
      have hnp1 : n + 1 = 2 * (k + 1) := by omega
      have hnm1 : n - 1 = 2 * k := by omega
      rw [hnp1, Nat.mul_div_right (k + 1) (by decide : 0 < 2)]
      rw [hnm1, Nat.mul_div_right k (by decide : 0 < 2)]
    have hdhigh : (n + 1) / 2 ≤ d := by
      have hgt : (n - 1) / 2 < d := Nat.lt_of_not_ge hlow
      omega
    unfold Psi
    have hsum5 : (∑ i ∈ Finset.Icc 0 (d - 1), alpha5 C t i) =
        alpha5 C t ((n - 1) / 2) := by
      refine Finset.sum_eq_single (a := (n - 1) / 2) ?_ ?_
      · intro i hi hne
        exact class1_alpha5_eq_zero_of_ne_threshold C t i htypes hcol h3 htotal hne
      · intro hnotmem
        have hmem : (n - 1) / 2 ∈ Finset.Icc 0 (d - 1) := by
          rw [Finset.mem_Icc]
          omega
        exact (hnotmem hmem).elim
    have h5z : (∑ i ∈ Finset.Icc 0 (d - 1), (alpha5 C t i : ℤ)) =
        (alpha5 C t ((n - 1) / 2) : ℤ) := by
      exact_mod_cast hsum5
    rw [h5z]
    have hge : (∑ i ∈ Finset.Icc 1 d, alpha3 C t i) ≥ alpha5 C t ((n - 1) / 2) :=
      class1_alpha3_cum_ge_alpha5_threshold C t d htypes hcol h3 hpar35 hpar36 hpar53 htotal hodd1 hdhigh
    exact sub_nonneg.mpr (by exact_mod_cast hge)
end N4Code
