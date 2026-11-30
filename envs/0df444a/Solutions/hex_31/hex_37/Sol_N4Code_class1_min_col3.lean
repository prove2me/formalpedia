-- Prove2me | solution 1 for N4Code.class1_min_col3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:34:17.550263+00:00
-- url     : https://prove2.me/submissions/9de14954-e04b-4ff1-b988-14c1a17e7a84

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_36.hex_14.Thm_N4Code_class1_psi_nonneg_c3zero
import Theorems.hex_e1.hex_03.Thm_N4Code_class1_psi_nonneg_c3one
import Theorems.hex_be.hex_04.Thm_N4Code_cumulative_nonneg


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (_h35 : count C 3 ≤ count C 5) (_h36 : count C 3 ≤ count C 6)
    (htotal : totalCounts C {1, 3, 5, 6} = n) (hodd1 : Odd (count C 1))
    (h3le1 : count C 3 ≤ 1) :
    UniversalBetter (replaceColumn C t col3) C := by
  let C' : Code n := replaceColumn C t col3
  have hcol' : C' t = col3 := by simp [C', replaceColumn]
  have hsame : ∀ u : Fin n, u ≠ t → C' u = C u := by
    intro u hu
    simp [C', replaceColumn, hu]
  by_cases hz : count C 3 = 0
  · -- Class-I-a: |3| = 0
    have hge : ∀ d ∈ Finset.Icc 1 n, Psi C t d ≥ 0 := by
      intro d hd
      exact class1_psi_nonneg_c3zero C t d (Finset.mem_Icc.mp hd).1 htypes hcol hz hpar35 hpar36 hpar53 htotal hodd1
    exact cumulative_nonneg C C' t hcol hcol' hsame hge
  · -- Class-I-b: |3| = 1 (paper eq. of2/eq. sa_5, eq. of4/eq. sa_6)
    have h3 : count C 3 = 1 := by omega
    have hodd3 : Odd (count C 3) := by rw [h3]; exact ⟨0, rfl⟩
    have hodd5 : Odd (count C 5) := by
      rw [← Nat.not_even_iff_odd]
      intro he5
      have hodd3' : ¬ Even (count C 3) := (Nat.not_even_iff_odd.mpr hodd3)
      exact hodd3' (hpar53.mp he5)
    have hge : ∀ d ∈ Finset.Icc 1 n, Psi C t d ≥ 0 := by
      intro d hd
      exact class1_psi_nonneg_c3one C t d (Finset.mem_Icc.mp hd).1 htypes hcol h3 hpar35 hpar36 hpar53 htotal hodd1 hodd5
    exact cumulative_nonneg C C' t hcol hcol' hsame hge
end N4Code
