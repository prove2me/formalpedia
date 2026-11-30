-- Prove2me | solution 1 for N4Code.class1_min
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:57:58.924758+00:00
-- url     : https://prove2.me/submissions/b7bd5933-f69a-487f-b2b5-75f0fa25e676

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_ba.hex_38.Thm_N4Code_argminType_eq_col3
import Theorems.hex_e6.hex_2d.Thm_N4Code_argminType_eq_col5
import Theorems.hex_c9.hex_c6.Thm_N4Code_argminType_eq_col6
import Theorems.hex_7b.hex_d8.Thm_N4Code_rowPermute_swap12_col5
import Theorems.hex_6b.hex_b3.Thm_N4Code_rowPermute_swap12_col3
import Theorems.hex_d7.hex_01.Thm_N4Code_rowPermute_swap12_col6
import Theorems.hex_b7.hex_11.Thm_N4Code_rowPermute_swap12_col1
import Theorems.hex_78.hex_b9.Thm_N4Code_Equivalent_swap12Code
import Theorems.hex_23.hex_fb.Thm_N4Code_colVal_col1
import Theorems.hex_1d.hex_0a.Thm_N4Code_count_swap12Code
import Theorems.hex_6e.hex_c9.Thm_N4Code_count_swap12Code_one
import Theorems.hex_56.hex_51.Thm_N4Code_count_swap12Code_five
import Theorems.hex_8c.hex_c1.Thm_N4Code_count_swap12Code_six
import Theorems.hex_71.hex_a8.Thm_N4Code_classI_hyps
import Theorems.hex_e1.hex_1f.Thm_N4Code_count_swap36Code_three
import Theorems.hex_b4.hex_85.Thm_N4Code_count_swap36Code_five
import Theorems.hex_f7.hex_1c.Thm_N4Code_count_swap36Code_six
import Theorems.hex_23.hex_44.Thm_N4Code_ClassI_swap36Code
import Theorems.hex_31.hex_37.Thm_N4Code_class1_min_col3
import Theorems.hex_25.hex_e3.Thm_N4Code_class1_min_col6_from_dom
import Theorems.hex_43.hex_41.Thm_N4Code_colVal_col3
import Theorems.hex_a7.hex_bd.Thm_N4Code_colVal_col5
import Theorems.hex_81.hex_6e.Thm_N4Code_colVal_col6
import Theorems.hex_4b.hex_45.Thm_N4Code_colVal_eq_five_iff_col5
import Theorems.hex_61.hex_a2.Thm_N4Code_colVal_eq_one_iff_col1
import Theorems.hex_5c.hex_6e.Thm_N4Code_colVal_eq_six_iff_col6
import Theorems.hex_12.hex_75.Thm_N4Code_colVal_eq_three_iff_col3
import Theorems.hex_8e.hex_24.Thm_N4Code_universalBetter_of_equivalent


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (h : ClassI C) (h0 : C t = col1)
    (hm : min (count C 3) (min (count C 5) (count C 6)) ≤ 1) :
    UniversalBetter (replaceColumn C t (argminType C)) C := by
  rcases classI_hyps C h with ⟨htypes, hpar35, hpar36, hpar53, htotal⟩
  have hodd1 : Odd (count C 1) := h.1
  by_cases h3min : count C 3 ≤ count C 5 ∧ count C 3 ≤ count C 6
  · -- argmin = col3
    have harg : argminType C = col3 := argminType_eq_col3 C h3min
    have h3le1 : count C 3 ≤ 1 := by
      have hmin : min (count C 3) (min (count C 5) (count C 6)) = count C 3 := by
        rw [Nat.min_eq_left (le_min h3min.1 h3min.2)]
      rw [hmin] at hm
      exact hm
    have hdom : UniversalBetter (replaceColumn C t col3) C :=
      class1_min_col3 C t htypes h0 hpar35 hpar36 hpar53 h3min.1 h3min.2 htotal hodd1 h3le1
    simpa [harg] using hdom
  · -- argmin ≠ 3
    by_cases h56 : count C 5 ≤ count C 6
    · -- argmin = col5 (swap12 reduction to |3| = min)
      have harg : argminType C = col5 := argminType_eq_col5 C h3min h56
      let Cs : Code n := swap12Code C
      have hEq : Equivalent C Cs := Equivalent_swap12Code C
      have htypes' : ∀ u : Fin n, colVal (Cs u) = 1 ∨ colVal (Cs u) = 3 ∨
          colVal (Cs u) = 5 ∨ colVal (Cs u) = 6 := by
        intro u
        rcases htypes u with h1' | h3' | h5' | h6'
        · have hc : C u = col1 := (colVal_eq_one_iff_col1 (C u)).1 h1'
          exact Or.inl (by simp [Cs, swap12Code, hc, rowPermute_swap12_col1, colVal_col1])
        · have hc : C u = col3 := (colVal_eq_three_iff_col3 (C u)).1 h3'
          exact Or.inr (Or.inr (Or.inl (by simp [Cs, swap12Code, hc, rowPermute_swap12_col3, colVal_col5])))
        · have hc : C u = col5 := (colVal_eq_five_iff_col5 (C u)).1 h5'
          exact Or.inr (Or.inl (by simp [Cs, swap12Code, hc, rowPermute_swap12_col5, colVal_col3]))
        · have hc : C u = col6 := (colVal_eq_six_iff_col6 (C u)).1 h6'
          exact Or.inr (Or.inr (Or.inr (by simp [Cs, swap12Code, hc, rowPermute_swap12_col6, colVal_col6])))
      have hcol' : Cs t = col1 := by
        simp [Cs, swap12Code, h0, rowPermute_swap12_col1]
      have hc1' : count Cs 1 = count C 1 := count_swap12Code_one C htypes
      have hc3' : count Cs 3 = count C 5 := count_swap12Code C htypes
      have hc5' : count Cs 5 = count C 3 := count_swap12Code_five C htypes
      have hc6' : count Cs 6 = count C 6 := count_swap12Code_six C htypes
      have hodd1' : Odd (count Cs 1) := by rw [hc1']; exact hodd1
      have hpar35' : Even (count Cs 5) ↔ Even (count Cs 6) := by
        rw [hc5', hc6']
        exact hpar53.symm.trans hpar35
      have hpar36' : Even (count Cs 3) ↔ Even (count Cs 6) := by
        rw [hc3', hc6']
        exact hpar35
      have hpar53' : Even (count Cs 5) ↔ Even (count Cs 3) := by
        rw [hc5', hc3']
        exact hpar53.symm
      have hnot35 : ¬ count C 3 ≤ count C 5 := by
        intro h35c
        by_cases h36c : count C 3 ≤ count C 6
        · exact h3min ⟨h35c, h36c⟩
        · have h63 : count C 6 < count C 3 := Nat.lt_of_not_ge h36c
          have h53 : count C 5 < count C 3 := lt_of_le_of_lt h56 h63
          omega
      have h35' : count Cs 3 ≤ count Cs 5 := by
        rw [hc3', hc5']
        omega
      have h36' : count Cs 3 ≤ count Cs 6 := by
        rw [hc3', hc6']
        exact h56
      have h5le1 : count C 5 ≤ 1 := by
        have h53' : count C 5 < count C 3 := Nat.lt_of_not_ge hnot35
        have hle : count C 5 ≤ min (count C 3) (min (count C 5) (count C 6)) := by
          rw [Nat.min_eq_left h56]
          rw [Nat.min_eq_right (le_of_lt h53')]
        omega
      have h3le1' : count Cs 3 ≤ 1 := by
        rw [hc3']
        exact h5le1
      have htotal' : totalCounts Cs {1, 3, 5, 6} = n := by
        unfold totalCounts
        calc
          (∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), count Cs i)
              = count C 1 + count C 5 + count C 3 + count C 6 := by
                simp [hc1', hc3', hc5', hc6', Finset.sum_insert]
                omega
          _ = n := by
            have hsum : count C 1 + count C 3 + count C 5 + count C 6 = n := by
              calc
                count C 1 + count C 3 + count C 5 + count C 6
                    = ∑ i ∈ ({1, 3, 5, 6} : Finset ℕ), count C i := by
                      simp [Finset.sum_insert]
                      omega
                _ = n := htotal
            omega
      have hdom' : UniversalBetter (replaceColumn Cs t col3) Cs :=
        class1_min_col3 Cs t htypes' hcol' hpar35' hpar36' hpar53' h35' h36' htotal' hodd1' h3le1'
      have hEq' : ∀ s' : Column,
          Equivalent (replaceColumn C t s') (replaceColumn Cs t (rowPermute swap12 s')) := by
        intro s'
        refine ⟨swap12, Equiv.refl (Fin n), (fun _ => false), ?_⟩
        intro u
        by_cases hu : u = t
        · subst u
          simp [replaceColumn, Cs]
        · simp [replaceColumn, hu, Cs, swap12Code]
      have hEq5 : Equivalent (replaceColumn C t col5) (replaceColumn Cs t col3) := by
        simpa [rowPermute_swap12_col5] using (hEq' col5)
      have hdom : UniversalBetter (replaceColumn C t col5) C :=
        universalBetter_of_equivalent (replaceColumn C t col5) (replaceColumn Cs t col3) C Cs
          hEq5 hEq hdom'
      simpa [harg] using hdom
    · -- argmin = col6 (3↔6 equivalence reduction to |3| = min)
      have harg : argminType C = col6 := argminType_eq_col6 C h3min h56
      let C36 : Code n := swap36Code C
      have h36Class : ClassI C36 := ClassI_swap36Code C h
      rcases classI_hyps C36 h36Class with ⟨htypes36, hpar3536, hpar3636, hpar5336, htotal36⟩
      have hodd136 : Odd (count C36 1) := h36Class.1
      have hcol36 : C36 t = col1 := by
        dsimp [C36]
        simp [swap36Code, h0, colVal_col1]
      have hc336 : count C36 3 = count C 6 := count_swap36Code_three C htypes
      have hc536 : count C36 5 = count C 5 := count_swap36Code_five C htypes
      have hc636 : count C36 6 = count C 3 := count_swap36Code_six C htypes
      have h65 : count C 6 < count C 5 := Nat.lt_of_not_ge h56
      have h56c : count C 6 ≤ count C 5 := le_of_lt h65
      have h36c : count C 6 ≤ count C 3 := by
        by_contra hnot
        have h36gt : count C 3 < count C 6 := Nat.lt_of_not_ge hnot
        have h35lt : count C 3 < count C 5 := lt_trans h36gt h65
        exact h3min ⟨le_of_lt h35lt, le_of_lt h36gt⟩
      have h3536 : count C36 3 ≤ count C36 5 := by
        rw [hc336, hc536]
        exact h56c
      have h3636 : count C36 3 ≤ count C36 6 := by
        rw [hc336, hc636]
        exact h36c
      have h6le1 : count C 6 ≤ 1 := by
        have hle : count C 6 ≤ min (count C 3) (min (count C 5) (count C 6)) := by
          rw [Nat.min_eq_right h56c]
          rw [Nat.min_eq_right h36c]
        omega
      have h3le136 : count C36 3 ≤ 1 := by
        rw [hc336]
        exact h6le1
      have hdom36 : UniversalBetter (replaceColumn C36 t col3) C36 :=
        class1_min_col3 C36 t htypes36 hcol36 hpar3536 hpar3636 hpar5336 h3536 h3636 htotal36 hodd136 h3le136
      have hdom : UniversalBetter (replaceColumn C t col6) C :=
        class1_min_col6_from_dom C t htypes hdom36
      simpa [harg] using hdom
end N4Code
