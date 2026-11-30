-- Prove2me | solution 1 for N4Code.class1_one_col3_strict_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:34:34.386154+00:00
-- url     : https://prove2.me/submissions/ae9f19b0-0db2-49b7-afe3-a938f859d0dc

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_87.hex_1e.Thm_N4Code_class1_psi_nonneg
import Theorems.hex_8d.hex_60.Thm_N4Code_class1_psi_pos_eq
import Theorems.hex_5b.hex_80.Thm_N4Code_cumulative_strict


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (h1 : count C 1 = 1) (hcol : C t = col1)
    (hpar35 : Even (count C 5) ↔ Even (count C 6))
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (h35 : count C 3 ≤ count C 5) (h36 : count C 3 ≤ count C 6)
    (htotal : totalCounts C {1, 3, 5, 6} = n)
    (hpos : 0 < count C 3) (heq : count C 3 = count C 6) :
    UniversalStrictBetter (replaceColumn C t col3) C := by
  let C' : Code n := replaceColumn C t col3
  have hcol' : C' t = col3 := by simp [C', replaceColumn]
  have hsame : ∀ u : Fin n, u ≠ t → C' u = C u := by
    intro u hu
    simp [C', replaceColumn, hu]
  have hn : 1 ≤ n := by
    have h1' : 1 ≤ count C 1 := by rw [h1]
    have hle : count C 1 ≤ n := by
      calc
        count C 1 ≤ ∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), count C i := by
          exact Finset.single_le_sum (by intro i _; exact Nat.zero_le _) (by simp)
        _ = n := htotal
    omega
  have hd : count C 3 + 1 ≤ n := by
    have hle' : count C 3 + count C 6 + count C 1 ≤ n := by
      calc
        count C 3 + count C 6 + count C 1 ≤
            ∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), count C i := by
          simp [Finset.sum_insert]
          omega
        _ = n := htotal
    omega
  have hge : ∀ d ∈ Finset.Icc 1 n, Psi C t d ≥ 0 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    exact class1_psi_nonneg C t d hd1 htypes h1 hcol hpar35 hpar36 hpar53 h35 h36 htotal hpos
  have hgt : ∃ d ∈ Finset.Icc 1 n, Psi C t d > 0 := by
    refine ⟨n, by simp [Finset.mem_Icc, hn], ?_⟩
    exact class1_psi_pos_eq C t htypes h1 hcol hpar35 hpar36 hpar53 h35 h36 htotal hpos heq hd
  exact cumulative_strict C C' t hcol hcol' hsame hge hgt
end N4Code
