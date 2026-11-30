-- Prove2me | solution 1 for N4Code.two_bit_flip
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:51:54.074661+00:00
-- url     : https://prove2.me/submissions/6a934202-d82b-4ac2-a6b1-0b859cdd3bc3

import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Theorems.hex_cf.hex_1f.Thm_N4Code_dOp2_le_dO_of_htrue_hfalse
import Theorems.hex_54.hex_81.Thm_N4Code_dRow_replace_27_2
import Theorems.hex_91.hex_de.Thm_N4Code_replace_27_eq
import Theorems.hex_13.hex_f5.Thm_N4Code_Z4_implies_htrue_hfalse
import Theorems.hex_1a.hex_a4.Thm_N4Code_z_partition
import Theorems.hex_3d.hex_74.Thm_N4Code_z_34_implies_not_A
import Theorems.hex_0f.hex_c7.Thm_N4Code_g2_bijective
import Theorems.hex_28.hex_b7.Thm_N4Code_z_rel_1
import Theorems.hex_13.hex_01.Thm_N4Code_z_rel_2
import Theorems.hex_f5.hex_50.Thm_N4Code_z_rel_3
import Theorems.hex_15.hex_ca.Thm_N4Code_z_rel_4
import Theorems.hex_00.hex_0f.Thm_N4Code_z_rel_5
import Theorems.hex_7e.hex_df.Thm_N4Code_hammingDist_row1_row2_eq
import Theorems.hex_76.hex_c1.Thm_N4Code_dPp2_eq_sub_two_of_htrue_hfalse
import Theorems.hex_cf.hex_57.Thm_N4Code_z4_empty_of_even
import Theorems.hex_f8.hex_ee.Thm_N4Code_dRow_ge_two_of_mismatch
import Theorems.hex_e1.hex_03.Thm_N4Code_z4_nonempty_cases
import Theorems.hex_42.hex_04.Thm_N4Code_z5_nonempty
import Theorems.hex_e5.hex_35.Thm_N4Code_not_odd_of_even
import Theorems.hex_90.hex_73.Thm_N4Code_Z5_implies_dRow
import Theorems.hex_c3.hex_05.Thm_N4Code_z45_empty_case2
import Theorems.hex_6b.hex_d9.Thm_N4Code_z45_empty_case3
import Theorems.hex_53.hex_f4.Thm_N4Code_z5_empty_case16
import Theorems.hex_81.hex_97.Thm_N4Code_compare_bij
import Theorems.hex_76.hex_40.Thm_N4Code_compare_bij_eq
import Theorems.hex_c2.hex_f3.Thm_N4Code_compare_bij_strict
import Theorems.hex_eb.hex_ac.Thm_N4Code_odd_of_not_even


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C C' : Code n) (t₁ t₂ : Fin n) (hne : t₁ ≠ t₂)
    (h1 : C t₁ = col1) (h7 : C t₂ = col7) (h3 : C' t₁ = col3) (h5 : C' t₂ = col5)
    (hsame : ∀ u : Fin n, u ≠ t₁ → u ≠ t₂ → C' u = C u)
    (h07 : Columns07 C) :
    UniversalBetter C' C ∧
      (UniversalEqual C' C ↔
        count C 1 = 1 ∧ count C 7 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧
          count C 6 = 0 ∧ (Odd (count C 3) ∨ Odd (count C 5))) ∧
      (UniversalStrictBetter C' C ↔
        ¬ (count C 1 = 1 ∧ count C 7 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧
          count C 6 = 0 ∧ (Odd (count C 3) ∨ Odd (count C 5)))) := by
  let S : Finset (Word n) := Finset.univ.filter
    (fun y => Z41 C t₁ t₂ y ∨ Z5 C t₁ t₂ y)
  let g : Word n ≃ Word n :=
    Equiv.ofBijective (g2 C t₁ t₂) (g2_bijective C C' t₁ t₂ hne h1 h7)
  have hnotA_of_4 : ∀ y : Word n, Z4 C t₁ t₂ y →
      ¬ (Z1 C t₁ t₂ y ∨ Z2 C t₁ t₂ y ∨ Z5 C t₁ t₂ y) := fun y hz4 =>
    z_34_implies_not_A C t₁ t₂ y (Or.inr hz4)
  have hnotA_of_41 : ∀ y : Word n, Z41 C t₁ t₂ y →
      ¬ (Z1 C t₁ t₂ y ∨ Z2 C t₁ t₂ y ∨ Z5 C t₁ t₂ y) := fun y hy41 =>
    hnotA_of_4 y hy41.1
  have hgt : ∀ y : Word n, y ∈ S → dCode C y > dCode C' (g y) := by
    intro y hyS
    simp [S] at hyS
    change dCode C y > dCode C' (g2 C t₁ t₂ y)
    rcases hyS with hy41 | hy5
    · have hnotA := hnotA_of_41 y hy41
      have hg2 : g2 C t₁ t₂ y = flipTwoBits t₁ t₂ y := by simp [g2, hnotA]
      have hz4 := z_rel_4 C C' t₁ t₂ hne h1 h7 h3 h5 hsame hy41.1
      rcases hz4 with ⟨hdC, hdC'f, _⟩
      rw [hg2, hdC, hdC'f]
      exact hy41.2
    · have hg2 : g2 C t₁ t₂ y = y := by simp [g2, Or.inr (Or.inr hy5)]
      have hz5d := Z5_implies_dRow C t₁ t₂ hne h1 h7 hy5
      rcases hz5d with ⟨hy1, hy2, hd13, hd30, hd34, hdO⟩
      have hz5r := z_rel_5 C C' t₁ t₂ hne h1 h7 h3 h5 hsame hy5
      rcases hz5r with ⟨hdC, hgtP, hdC'⟩
      have hPp : dPp2 C t₁ t₂ y = dP C y - 2 :=
        dPp2_eq_sub_two_of_htrue_hfalse C t₁ t₂ hne h1 h7 y hy1 hy2
      have hRow2_ge_2 : 2 ≤ dRow C 2 y := by
        have hne1 : y t₁ ≠ row C ⟨2, by decide⟩ t₁ := by
          simp [row, colBit, h1, col1, hy1]
        have hne2 : y t₂ ≠ row C ⟨2, by decide⟩ t₂ := by
          simp [row, colBit, h7, col7, hy2]
        change 2 ≤ dRow C ⟨2, by decide⟩ y
        exact dRow_ge_two_of_mismatch C ⟨2, by decide⟩ t₁ t₂ hne y hne1 hne2
      have hPp_lt_O : dPp2 C t₁ t₂ y < dO C y := by
        rw [hPp]
        --change dP C y - 2 < dO C y
        change dRow C 2 y - 2 < dO C y
        omega
      have hPp_lt_P : dPp2 C t₁ t₂ y < dP C y := by
        rw [hPp]
        --change dP C y - 2 < dP C y
        change dRow C 2 y - 2 < dRow C 2 y
        omega
      have hPp_lt_min : dPp2 C t₁ t₂ y < min (dO C y) (dP C y) :=
        lt_min hPp_lt_O hPp_lt_P
      have hrep : C' = replaceColumn (replaceColumn C t₁ col3) t₂ col5 :=
        replace_27_eq C C' t₁ t₂ hne h3 h5 hsame
      have hdC'p : dCode C' y = dPp2 C t₁ t₂ y := by
        rw [hdC']
        rw [hrep]
        change dRow (replaceColumn (replaceColumn C t₁ col3) t₂ col5) ⟨2, by decide⟩ y =
          dRow C ⟨2, by decide⟩ (flipTwoBits t₁ t₂ y)
        rw [dRow_replace_27_2 C t₁ t₂ hne y h1 h7]
      rw [hg2, hdC, hdC'p]
      exact hPp_lt_min
  have heq : ∀ y : Word n, y ∉ S → dCode C y = dCode C' (g y) := by
    intro y hyS
    simp [S] at hyS
    change dCode C y = dCode C' (g2 C t₁ t₂ y)
    have hnot41 : ¬ Z41 C t₁ t₂ y := hyS.1
    have hnot5 : ¬ Z5 C t₁ t₂ y := hyS.2
    rcases z_partition C C t₁ t₂ y with ⟨i, hi, _⟩
    fin_cases i
    · have hz1 : Z1 C t₁ t₂ y := by simpa [ZSet] using hi
      have hg2 : g2 C t₁ t₂ y = y := by simp [g2, Or.inl hz1]
      rw [hg2]
      exact z_rel_1 C C' t₁ t₂ hne h1 h7 h3 h5 hsame hz1
    · have hz2 : Z2 C t₁ t₂ y := by simpa [ZSet] using hi
      have hg2 : g2 C t₁ t₂ y = y := by simp [g2, Or.inr (Or.inl hz2)]
      rw [hg2]
      exact (z_rel_2 C C' t₁ t₂ hne h1 h7 h3 h5 hsame hz2).1
    · have hz3 : Z3 C t₁ t₂ y := by simpa [ZSet] using hi
      have hnotA := z_34_implies_not_A C t₁ t₂ y (Or.inl hz3)
      have hg2 : g2 C t₁ t₂ y = flipTwoBits t₁ t₂ y := by simp [g2, hnotA]
      rw [hg2]
      exact (z_rel_3 C C' t₁ t₂ hne h1 h7 h3 h5 hsame hz3).1
    · have hz4 : Z4 C t₁ t₂ y := by simpa [ZSet] using hi
      have hz4r := z_rel_4 C C' t₁ t₂ hne h1 h7 h3 h5 hsame hz4
      rcases hz4r with ⟨hdC, hdC'f, hdPge⟩
      have hnotA := z_34_implies_not_A C t₁ t₂ y (Or.inr hz4)
      have hg2 : g2 C t₁ t₂ y = flipTwoBits t₁ t₂ y := by simp [g2, hnotA]
      rw [hg2]
      have hmin_le : min (dO C y) (dP C y) ≤ dOp2 C t₁ t₂ y := by
        exact le_of_not_gt (fun hgt => hnot41 ⟨hz4, hgt⟩)
      have hOp_le_O : dOp2 C t₁ t₂ y ≤ dO C y := by
        have hor := Z4_implies_htrue_hfalse C t₁ t₂ hne h1 h7 hz4
        rcases hor with ⟨hy1, hy2⟩
        exact dOp2_le_dO_of_htrue_hfalse C t₁ t₂ hne h1 h7 y hy1 hy2
      have hmin_ge : dOp2 C t₁ t₂ y ≤ min (dO C y) (dP C y) := by
        have hdPge' : dOp2 C t₁ t₂ y ≤ dP C y := by
          rw [hdC'f] at hdPge
          exact hdPge
        exact le_min hOp_le_O hdPge'
      rw [hdC, hdC'f]
      exact le_antisymm hmin_le hmin_ge
    · exfalso
      exact hnot5 (by simpa [ZSet] using hi)
  have hbetter : UniversalBetter C' C := compare_bij C C' S g hgt heq
  have heqiffS : UniversalEqual C' C ↔ S = ∅ := by
    constructor
    · intro hU
      by_contra hSne
      have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne
      rcases hS with ⟨y, hy⟩
      have hStrict := compare_bij_strict C C' S g hgt heq ⟨y, hy⟩
      have hgt4 : lambda C' (1 / 4 : ℝ) > lambda C (1 / 4) :=
        hStrict (1 / 4) (by norm_num) (by norm_num)
      have heq4 : lambda C' (1 / 4 : ℝ) = lambda C (1 / 4) :=
        hU (1 / 4) (by norm_num) (by norm_num)
      rw [heq4] at hgt4
      exact (lt_irrefl _ hgt4)
    · intro hSempty
      have heq' : ∀ y : Word n, dCode C y = dCode C' (g y) := by
        intro y
        have hy0 : y ∉ S := by
          rw [hSempty]
          simp
        exact heq y hy0
      exact compare_bij_eq C C' g heq'
  have hSempty : S = ∅ ↔ (∀ y : Word n, ¬ Z41 C t₁ t₂ y ∧ ¬ Z5 C t₁ t₂ y) := by
    constructor
    · intro hSempty y
      have hy0 : ¬ (Z41 C t₁ t₂ y ∨ Z5 C t₁ t₂ y) := by
        intro h
        have hyS : y ∈ S := by simp [S, h]
        rw [hSempty] at hyS
        simp at hyS
      exact ⟨fun h41 => hy0 (Or.inl h41), fun h5 => hy0 (Or.inr h5)⟩
    · intro hAll
      ext y
      constructor
      · intro hyS
        simp [S] at hyS
        rcases hyS with h41 | h5
        · exact False.elim ((hAll y).1 h41)
        · exact False.elim ((hAll y).2 h5)
      · intro hy
        simp at hy
  have hempty_canon : (∀ y : Word n, ¬ Z41 C t₁ t₂ y ∧ ¬ Z5 C t₁ t₂ y) ↔
      (count C 1 = 1 ∧ count C 7 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧
        count C 6 = 0 ∧ (Odd (count C 3) ∨ Odd (count C 5))) := by
    by_cases h2e : Even (count C 2)
    · by_cases h3e : Even (count C 3)
      · by_cases h4e : Even (count C 4)
        · by_cases h5e : Even (count C 5)
          · -- case 9: all even
            constructor
            · intro hAll
              exfalso
              have hweven : Even (hammingDist (row1 C) (row2 C)) := by
                rw [hammingDist_row1_row2_eq C h07]
                rcases h2e with ⟨a, ha⟩
                rcases h3e with ⟨b, hb⟩
                rcases h4e with ⟨c, hc⟩
                rcases h5e with ⟨d, hd⟩
                exact ⟨a + b + c + d, by omega⟩
              have hnot16 : ¬ (Even (count C 2) ∧ Even (count C 4) ∧
                  Odd (count C 3) ∧ Odd (count C 5)) := by
                intro h
                exact (not_odd_of_even h3e) h.2.2.1
              rcases z5_nonempty C t₁ t₂ hne h1 h7 h07
                (Or.inr (Or.inr ⟨hweven, hnot16⟩)) with ⟨y, hy5⟩
              exact (hAll y).2 hy5
            · intro hcanon
              exfalso
              rcases hcanon with ⟨_, _, _, _, _, h3or5⟩
              rcases h3or5 with h3o | h5o
              · exact (not_odd_of_even h3e) h3o
              · exact (not_odd_of_even h5e) h5o
          · -- case 3: |5| odd, |2|,|3|,|4| even
            have hz3 := z45_empty_case3 C t₁ t₂ hne h1 h7 h07
              ⟨odd_of_not_even h5e, h2e, h3e, h4e⟩
            constructor
            · intro hAll
              rcases (hz3.mp hAll) with ⟨h1c, h7c, h2c, h4c, h6c, h3e', h5o'⟩
              exact ⟨h1c, h7c, h2c, h4c, h6c, Or.inr h5o'⟩
            · intro hcanon
              rcases hcanon with ⟨h1c, h7c, h2c, h4c, h6c, h3or5⟩
              have h5o' : Odd (count C 5) := by
                rcases h3or5 with h3o | h5o
                · exact False.elim (not_odd_of_even h3e h3o)
                · exact h5o
              exact (hz3.mpr ⟨h1c, h7c, h2c, h4c, h6c, h3e, h5o'⟩)
        · by_cases h5e : Even (count C 5)
          · -- case 8: |2|,|3|,|5| even, |4| odd
            constructor
            · intro hAll
              exfalso
              rcases z5_nonempty C t₁ t₂ hne h1 h7 h07
                (Or.inr (Or.inl ⟨h2e, h3e, h5e, odd_of_not_even h4e⟩)) with ⟨y, hy5⟩
              exact (hAll y).2 hy5
            · intro hcanon
              exfalso
              rcases hcanon with ⟨_, _, _, _, _, h3or5⟩
              rcases h3or5 with h3o | h5o
              · exact (not_odd_of_even h3e) h3o
              · exact (not_odd_of_even h5e) h5o
          · -- case 14: |4|,|5| odd
            constructor
            · intro hAll
              exfalso
              have hweven : Even (hammingDist (row1 C) (row2 C)) := by
                rw [hammingDist_row1_row2_eq C h07]
                rcases h2e with ⟨a, ha⟩
                rcases h3e with ⟨b, hb⟩
                have h4o : Odd (count C 4) := odd_of_not_even h4e
                rcases h4o with ⟨c, hc⟩
                have h5o : Odd (count C 5) := odd_of_not_even h5e
                rcases h5o with ⟨d, hd⟩
                exact ⟨a + b + c + d + 1, by omega⟩
              have hnot16 : ¬ (Even (count C 2) ∧ Even (count C 4) ∧
                  Odd (count C 3) ∧ Odd (count C 5)) := by
                intro h
                exact h4e h.2.1
              rcases z5_nonempty C t₁ t₂ hne h1 h7 h07
                (Or.inr (Or.inr ⟨hweven, hnot16⟩)) with ⟨y, hy5⟩
              exact (hAll y).2 hy5
            · intro hcanon
              exfalso
              rcases hcanon with ⟨_, _, _, h4c, _, _⟩
              exact h4e (by rw [h4c]; exact ⟨0, rfl⟩)
      · by_cases h4e : Even (count C 4)
        · by_cases h5e : Even (count C 5)
          · -- case 2: |3| odd, |2|,|4|,|5| even
            have hz2 := z45_empty_case2 C t₁ t₂ hne h1 h7 h07
              ⟨odd_of_not_even h3e, h2e, h4e, h5e⟩
            constructor
            · intro hAll
              rcases (hz2.mp hAll) with ⟨h1c, h7c, h2c, h4c, h6c, h3o', h5e'⟩
              exact ⟨h1c, h7c, h2c, h4c, h6c, Or.inl h3o'⟩
            · intro hcanon
              rcases hcanon with ⟨h1c, h7c, h2c, h4c, h6c, h3or5⟩
              have h3o' : Odd (count C 3) := by
                rcases h3or5 with h3o | h5o
                · exact h3o
                · exact False.elim (not_odd_of_even h5e h5o)
              exact (hz2.mpr ⟨h1c, h7c, h2c, h4c, h6c, h3o', h5e⟩)
          · -- case 16: |2|,|4| even, |3|,|5| odd
            have hweven : Even (hammingDist (row1 C) (row2 C)) := by
              rw [hammingDist_row1_row2_eq C h07]
              rcases h2e with ⟨a, ha⟩
              have h3o : Odd (count C 3) := odd_of_not_even h3e
              rcases h3o with ⟨b, hb⟩
              rcases h4e with ⟨c, hc⟩
              have h5o : Odd (count C 5) := odd_of_not_even h5e
              rcases h5o with ⟨d, hd⟩
              exact ⟨a + b + c + d + 1, by omega⟩
            have h41empty : ∀ y : Word n, ¬ Z41 C t₁ t₂ y :=
              z4_empty_of_even C t₁ t₂ hne h1 h7 h07 hweven
            have hz5iff : (∀ y : Word n, ¬ Z5 C t₁ t₂ y) ↔
                (count C 1 = 1 ∧ count C 7 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧
                  count C 6 = 0 ∧ Odd (count C 3) ∧ Odd (count C 5)) :=
              z5_empty_case16 C t₁ t₂ hne h1 h7 h07
                ⟨h2e, h4e, odd_of_not_even h3e, odd_of_not_even h5e⟩
            constructor
            · intro hAll
              rcases (hz5iff.mp (fun y => (hAll y).2)) with
                ⟨h1c, h7c, h2c, h4c, h6c, h3o, h5o⟩
              exact ⟨h1c, h7c, h2c, h4c, h6c, Or.inl h3o⟩
            · intro hcanon
              rcases hcanon with ⟨h1c, h7c, h2c, h4c, h6c, h3or5⟩
              intro y
              constructor
              · exact h41empty y
              · exact (hz5iff.mpr ⟨h1c, h7c, h2c, h4c, h6c,
                  odd_of_not_even h3e, odd_of_not_even h5e⟩) y
        · by_cases h5e : Even (count C 5)
          · -- case 12: |3|,|4| odd
            constructor
            · intro hAll
              exfalso
              have hweven : Even (hammingDist (row1 C) (row2 C)) := by
                rw [hammingDist_row1_row2_eq C h07]
                rcases h2e with ⟨a, ha⟩
                have h3o : Odd (count C 3) := odd_of_not_even h3e
                rcases h3o with ⟨b, hb⟩
                have h4o : Odd (count C 4) := odd_of_not_even h4e
                rcases h4o with ⟨c, hc⟩
                rcases h5e with ⟨d, hd⟩
                exact ⟨a + b + c + d + 1, by omega⟩
              have hnot16 : ¬ (Even (count C 2) ∧ Even (count C 4) ∧
                  Odd (count C 3) ∧ Odd (count C 5)) := by
                intro h
                exact h4e h.2.1
              rcases z5_nonempty C t₁ t₂ hne h1 h7 h07
                (Or.inr (Or.inr ⟨hweven, hnot16⟩)) with ⟨y, hy5⟩
              exact (hAll y).2 hy5
            · intro hcanon
              exfalso
              rcases hcanon with ⟨_, _, _, h4c, _, _⟩
              exact h4e (by rw [h4c]; exact ⟨0, rfl⟩)
          · -- case 6: |3|,|4|,|5| odd
            constructor
            · intro hAll
              exfalso
              have hwodd : Odd (hammingDist (row1 C) (row2 C)) := by
                rw [hammingDist_row1_row2_eq C h07]
                rcases h2e with ⟨a, ha⟩
                have h3o : Odd (count C 3) := odd_of_not_even h3e
                rcases h3o with ⟨b, hb⟩
                have h4o : Odd (count C 4) := odd_of_not_even h4e
                rcases h4o with ⟨c, hc⟩
                have h5o : Odd (count C 5) := odd_of_not_even h5e
                rcases h5o with ⟨d, hd⟩
                exact ⟨a + b + c + d + 1, by omega⟩
              rcases z4_nonempty_cases C t₁ t₂ hne h1 h7 h07 hwodd
                (Or.inr (Or.inr (Or.inr ⟨h2e, odd_of_not_even h3e,
                  odd_of_not_even h4e, odd_of_not_even h5e⟩))) with ⟨y, hy41⟩
              exact (hAll y).1 hy41
            · intro hcanon
              exfalso
              rcases hcanon with ⟨_, _, _, h4c, _, _⟩
              exact h4e (by rw [h4c]; exact ⟨0, rfl⟩)
    · by_cases h3e : Even (count C 3)
      · by_cases h4e : Even (count C 4)
        · by_cases h5e : Even (count C 5)
          · -- case 1: |2| odd, |3|,|4|,|5| even
            constructor
            · intro hAll
              exfalso
              have hwodd : Odd (hammingDist (row1 C) (row2 C)) := by
                rw [hammingDist_row1_row2_eq C h07]
                have h2o : Odd (count C 2) := odd_of_not_even h2e
                rcases h2o with ⟨a, ha⟩
                rcases h3e with ⟨b, hb⟩
                rcases h4e with ⟨c, hc⟩
                rcases h5e with ⟨d, hd⟩
                exact ⟨a + b + c + d, by omega⟩
              rcases z4_nonempty_cases C t₁ t₂ hne h1 h7 h07 hwodd
                (Or.inl ⟨odd_of_not_even h2e, h3e, h4e, h5e⟩) with ⟨y, hy41⟩
              exact (hAll y).1 hy41
            · intro hcanon
              exfalso
              rcases hcanon with ⟨_, _, h2c, _, _, _⟩
              exact h2e (by rw [h2c]; exact ⟨0, rfl⟩)
          · -- case 11: |2|,|5| odd
            constructor
            · intro hAll
              exfalso
              have hweven : Even (hammingDist (row1 C) (row2 C)) := by
                rw [hammingDist_row1_row2_eq C h07]
                have h2o : Odd (count C 2) := odd_of_not_even h2e
                rcases h2o with ⟨a, ha⟩
                rcases h3e with ⟨b, hb⟩
                rcases h4e with ⟨c, hc⟩
                have h5o : Odd (count C 5) := odd_of_not_even h5e
                rcases h5o with ⟨d, hd⟩
                exact ⟨a + b + c + d + 1, by omega⟩
              have hnot16 : ¬ (Even (count C 2) ∧ Even (count C 4) ∧
                  Odd (count C 3) ∧ Odd (count C 5)) := by
                intro h
                exact (not_odd_of_even h3e) h.2.2.1
              rcases z5_nonempty C t₁ t₂ hne h1 h7 h07
                (Or.inr (Or.inr ⟨hweven, hnot16⟩)) with ⟨y, hy5⟩
              exact (hAll y).2 hy5
            · intro hcanon
              exfalso
              rcases hcanon with ⟨_, _, h2c, _, _, _⟩
              exact h2e (by rw [h2c]; exact ⟨0, rfl⟩)
        · by_cases h5e : Even (count C 5)
          · -- case 13: |2|,|4| odd
            constructor
            · intro hAll
              exfalso
              have hweven : Even (hammingDist (row1 C) (row2 C)) := by
                rw [hammingDist_row1_row2_eq C h07]
                have h2o : Odd (count C 2) := odd_of_not_even h2e
                rcases h2o with ⟨a, ha⟩
                rcases h3e with ⟨b, hb⟩
                have h4o : Odd (count C 4) := odd_of_not_even h4e
                rcases h4o with ⟨c, hc⟩
                rcases h5e with ⟨d, hd⟩
                exact ⟨a + b + c + d + 1, by omega⟩
              have hnot16 : ¬ (Even (count C 2) ∧ Even (count C 4) ∧
                  Odd (count C 3) ∧ Odd (count C 5)) := by
                intro h
                exact h2e h.1
              rcases z5_nonempty C t₁ t₂ hne h1 h7 h07
                (Or.inr (Or.inr ⟨hweven, hnot16⟩)) with ⟨y, hy5⟩
              exact (hAll y).2 hy5
            · intro hcanon
              exfalso
              rcases hcanon with ⟨_, _, h2c, _, _, _⟩
              exact h2e (by rw [h2c]; exact ⟨0, rfl⟩)
          · -- case 5: |2|,|4|,|5| odd
            constructor
            · intro hAll
              exfalso
              have hwodd : Odd (hammingDist (row1 C) (row2 C)) := by
                rw [hammingDist_row1_row2_eq C h07]
                have h2o : Odd (count C 2) := odd_of_not_even h2e
                rcases h2o with ⟨a, ha⟩
                rcases h3e with ⟨b, hb⟩
                have h4o : Odd (count C 4) := odd_of_not_even h4e
                rcases h4o with ⟨c, hc⟩
                have h5o : Odd (count C 5) := odd_of_not_even h5e
                rcases h5o with ⟨d, hd⟩
                exact ⟨a + b + c + d + 1, by omega⟩
              rcases z4_nonempty_cases C t₁ t₂ hne h1 h7 h07 hwodd
                (Or.inr (Or.inr (Or.inl ⟨odd_of_not_even h2e, h3e,
                  odd_of_not_even h4e, odd_of_not_even h5e⟩))) with ⟨y, hy41⟩
              exact (hAll y).1 hy41
            · intro hcanon
              exfalso
              rcases hcanon with ⟨_, _, h2c, _, _, _⟩
              exact h2e (by rw [h2c]; exact ⟨0, rfl⟩)
      · by_cases h4e : Even (count C 4)
        · by_cases h5e : Even (count C 5)
          · -- case 10: |2|,|3| odd
            constructor
            · intro hAll
              exfalso
              have hweven : Even (hammingDist (row1 C) (row2 C)) := by
                rw [hammingDist_row1_row2_eq C h07]
                have h2o : Odd (count C 2) := odd_of_not_even h2e
                rcases h2o with ⟨a, ha⟩
                have h3o : Odd (count C 3) := odd_of_not_even h3e
                rcases h3o with ⟨b, hb⟩
                rcases h4e with ⟨c, hc⟩
                rcases h5e with ⟨d, hd⟩
                exact ⟨a + b + c + d + 1, by omega⟩
              have hnot16 : ¬ (Even (count C 2) ∧ Even (count C 4) ∧
                  Odd (count C 3) ∧ Odd (count C 5)) := by
                intro h
                exact h2e h.1
              rcases z5_nonempty C t₁ t₂ hne h1 h7 h07
                (Or.inr (Or.inr ⟨hweven, hnot16⟩)) with ⟨y, hy5⟩
              exact (hAll y).2 hy5
            · intro hcanon
              exfalso
              rcases hcanon with ⟨_, _, h2c, _, _, _⟩
              exact h2e (by rw [h2c]; exact ⟨0, rfl⟩)
          · -- case 7: |2|,|3|,|5| odd
            constructor
            · intro hAll
              exfalso
              rcases z5_nonempty C t₁ t₂ hne h1 h7 h07
                (Or.inl ⟨odd_of_not_even h2e, odd_of_not_even h3e,
                  odd_of_not_even h5e, h4e⟩) with ⟨y, hy5⟩
              exact (hAll y).2 hy5
            · intro hcanon
              exfalso
              rcases hcanon with ⟨_, _, h2c, _, _, _⟩
              exact h2e (by rw [h2c]; exact ⟨0, rfl⟩)
        · by_cases h5e : Even (count C 5)
          · -- case 4: |2|,|3|,|4| odd, |5| even
            constructor
            · intro hAll
              exfalso
              have hwodd : Odd (hammingDist (row1 C) (row2 C)) := by
                rw [hammingDist_row1_row2_eq C h07]
                have h2o : Odd (count C 2) := odd_of_not_even h2e
                rcases h2o with ⟨a, ha⟩
                have h3o : Odd (count C 3) := odd_of_not_even h3e
                rcases h3o with ⟨b, hb⟩
                have h4o : Odd (count C 4) := odd_of_not_even h4e
                rcases h4o with ⟨c, hc⟩
                rcases h5e with ⟨d, hd⟩
                exact ⟨a + b + c + d + 1, by omega⟩
              rcases z4_nonempty_cases C t₁ t₂ hne h1 h7 h07 hwodd
                (Or.inr (Or.inl ⟨odd_of_not_even h2e, odd_of_not_even h3e,
                  odd_of_not_even h4e, h5e⟩)) with ⟨y, hy41⟩
              exact (hAll y).1 hy41
            · intro hcanon
              exfalso
              rcases hcanon with ⟨_, _, h2c, _, _, _⟩
              exact h2e (by rw [h2c]; exact ⟨0, rfl⟩)
          · -- case 15: all odd
            constructor
            · intro hAll
              exfalso
              have hweven : Even (hammingDist (row1 C) (row2 C)) := by
                rw [hammingDist_row1_row2_eq C h07]
                have h2o : Odd (count C 2) := odd_of_not_even h2e
                rcases h2o with ⟨a, ha⟩
                have h3o : Odd (count C 3) := odd_of_not_even h3e
                rcases h3o with ⟨b, hb⟩
                have h4o : Odd (count C 4) := odd_of_not_even h4e
                rcases h4o with ⟨c, hc⟩
                have h5o : Odd (count C 5) := odd_of_not_even h5e
                rcases h5o with ⟨d, hd⟩
                exact ⟨a + b + c + d + 2, by omega⟩
              have hnot16 : ¬ (Even (count C 2) ∧ Even (count C 4) ∧
                  Odd (count C 3) ∧ Odd (count C 5)) := by
                intro h
                exact h2e h.1
              rcases z5_nonempty C t₁ t₂ hne h1 h7 h07
                (Or.inr (Or.inr ⟨hweven, hnot16⟩)) with ⟨y, hy5⟩
              exact (hAll y).2 hy5
            · intro hcanon
              exfalso
              rcases hcanon with ⟨_, _, h2c, _, _, _⟩
              exact h2e (by rw [h2c]; exact ⟨0, rfl⟩)
  have hstrict_iff : UniversalStrictBetter C' C ↔
      ¬ (count C 1 = 1 ∧ count C 7 = 1 ∧ count C 2 = 0 ∧ count C 4 = 0 ∧
        count C 6 = 0 ∧ (Odd (count C 3) ∨ Odd (count C 5))) := by
    constructor
    · intro hs hcondA
      have hU : UniversalEqual C' C := heqiffS.mpr (hSempty.mpr (hempty_canon.mpr hcondA))
      have hgt4 : lambda C' (1 / 4 : ℝ) > lambda C (1 / 4) :=
        hs (1 / 4) (by norm_num) (by norm_num)
      have heq4 : lambda C' (1 / 4 : ℝ) = lambda C (1 / 4) :=
        hU (1 / 4) (by norm_num) (by norm_num)
      rw [heq4] at hgt4
      exact (lt_irrefl _ hgt4)
    · intro hnotCondA
      have hSne : S ≠ ∅ := by
        intro hSempty0
        exact hnotCondA (hempty_canon.mp (hSempty.mp hSempty0))
      have hSne' : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne
      rcases hSne' with ⟨y, hy⟩
      exact compare_bij_strict C C' S g hgt heq ⟨y, hy⟩
  exact ⟨hbetter, heqiffS.trans (hSempty.trans hempty_canon), hstrict_iff⟩
end N4Code
