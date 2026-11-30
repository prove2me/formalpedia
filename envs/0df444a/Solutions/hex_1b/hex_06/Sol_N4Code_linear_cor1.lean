-- Prove2me | solution 1 for N4Code.linear_cor1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:50:17.572057+00:00
-- url     : https://prove2.me/submissions/14ff79cd-fec5-4ae0-addf-fdb42db8c19b

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_f7.hex_25.Thm_N4Code_universalEqual_of_equiv_left
import Theorems.hex_4f.hex_bd.Thm_N4Code_universalEqual_symm
import Theorems.hex_19.hex_a2.Thm_N4Code_universalEqual_trans
import Theorems.hex_bc.hex_fc.Thm_N4Code_universalStrictBetter_of_eq_right
import Theorems.hex_4d.hex_2b.Thm_N4Code_universalStrictBetter_of_eq_left
import Theorems.hex_69.hex_30.Thm_N4Code_same_parity_3m2_6_5p_of
import Theorems.hex_15.hex_4c.Thm_N4Code_same_parity_5p_6p2_3m2_of
import Theorems.hex_4f.hex_c5.Thm_N4Code_same_parity_3m2_6p_5_of
import Theorems.hex_8f.hex_ba.Thm_N4Code_linearCode_swap23_equiv
import Theorems.hex_b4.hex_62.Thm_N4Code_linearCode_swap13_equiv
import Theorems.hex_50.hex_16.Thm_N4Code_universalEqual_of_cast
import Theorems.hex_fd.hex_3a.Thm_N4Code_universalStrictBetter_of_cast
import Theorems.hex_d1.hex_6b.Thm_N4Code_equivalent_of_cast
import Theorems.hex_8c.hex_c8.Thm_N4Code_linear_compare
import Theorems.hex_88.hex_35.Thm_N4Code_equivalent_symm
import Theorems.hex_38.hex_f7.Thm_N4Code_equivalent_trans
import Theorems.hex_c4.hex_b8.Thm_N4Code_universalEqual_of_equivalent
import Theorems.hex_37.hex_96.Thm_N4Code_universalStrictBetter_of_equivalent


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (n3 n5 n6 : ℕ) (hn3 : n3 ≥ 2) :
    let n := n3 + n5 + n6
    let C : Code n := linearCode n3 n5 n6
    let C' : Code n :=
      cast (congrArg Code (by omega : (n3 - 2) + n5 + (n6 + 2) = n))
        (linearCode (n3 - 2) n5 (n6 + 2))
    ((SameParity n3 (n5 + 1) n6 ∧ n3 ≥ n6 + 3 ∧ n5 ≥ n6 - 1) ∨
      (SameParity n3 n5 (n6 + 1) ∧ n3 ≥ n6 + 4 ∧ n5 ≥ n6 + 1)) →
      UniversalStrictBetter C' C := by
  intro n C C' h
  have hn3pos : n3 > 0 := by omega
  -- intermediate codes (cast to Fin n)
  let A : Code n :=
    cast (congrArg Code (by omega : (n3 - 1) + (n5 + 1) + n6 = n)) (linearCode (n3 - 1) (n5 + 1) n6)
  let B : Code n :=
    cast (congrArg Code (by omega : (n3 - 2) + (n5 + 1) + (n6 + 1) = n)) (linearCode (n3 - 2) (n5 + 1) (n6 + 1))
  let A2 : Code n :=
    cast (congrArg Code (by omega : (n3 - 1) + n5 + (n6 + 1) = n)) (linearCode (n3 - 1) n5 (n6 + 1))
  rcases h with h1 | h2
  · rcases h1 with ⟨hpar, hn36, hn56m⟩
    -- step 1: A = C
    have hA : UniversalEqual A C := by
      simpa [A, C] using (linear_compare n3 n5 n6 hn3pos).1 hpar
    -- step 2: B > A via the permuted 3→6 change
    have hstep2' : UniversalStrictBetter
        (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 1) + (n5 + 1) = (n3 - 1) + n6 + (n5 + 1)))
          (linearCode (n3 - 2) (n6 + 1) (n5 + 1)))
        (linearCode (n3 - 1) n6 (n5 + 1)) := by
      have hpar3 : SameParity ((n3 - 1) - 1) n6 (n5 + 1) := by
        -- (n3−1)−1 = n3−2; same_parity_3m2_6_5p_of hpar
        simpa [Nat.sub_sub] using (same_parity_3m2_6_5p_of (by omega : 2 ≤ n3) hpar)
      have hcmp := (linear_compare (n3 - 1) n6 (n5 + 1) (by omega : n3 - 1 > 0)).2.2
        (by omega : n6 ≤ n3 - 1) (by omega : n6 ≤ n5 + 1) hpar3
      exact hcmp.2 (by omega : n3 - 1 > n6 + 1)
    have hstep2 : UniversalStrictBetter B A := by
      -- transport to Fin n
      have h2' : UniversalStrictBetter
          (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 1) + (n5 + 1) = n))
            (linearCode (n3 - 2) (n6 + 1) (n5 + 1)))
          (cast (congrArg Code (by omega : (n3 - 1) + n6 + (n5 + 1) = n))
            (linearCode (n3 - 1) n6 (n5 + 1))) := by
        simpa using (universalStrictBetter_of_cast (by omega : (n3 - 1) + n6 + (n5 + 1) = n) hstep2')
      have eB : Equivalent
          (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 1) + (n5 + 1) = n))
            (linearCode (n3 - 2) (n6 + 1) (n5 + 1))) B := by
        have e0 : Equivalent
            (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 1) + (n5 + 1) = (n3 - 2) + (n5 + 1) + (n6 + 1)))
              (linearCode (n3 - 2) (n6 + 1) (n5 + 1)))
            (linearCode (n3 - 2) (n5 + 1) (n6 + 1)) :=
          linearCode_swap23_equiv (n3 - 2) (n5 + 1) (n6 + 1)
        have e1 := equivalent_of_cast (by omega : (n3 - 2) + (n5 + 1) + (n6 + 1) = n) e0
        simpa [B] using e1
      have eA : Equivalent
          (cast (congrArg Code (by omega : (n3 - 1) + n6 + (n5 + 1) = n))
            (linearCode (n3 - 1) n6 (n5 + 1))) A := by
        have e0 : Equivalent
            (cast (congrArg Code (by omega : (n3 - 1) + n6 + (n5 + 1) = (n3 - 1) + (n5 + 1) + n6))
              (linearCode (n3 - 1) n6 (n5 + 1)))
            (linearCode (n3 - 1) (n5 + 1) n6) :=
          linearCode_swap23_equiv (n3 - 1) (n5 + 1) n6
        have e1 := equivalent_of_cast (by omega : (n3 - 1) + (n5 + 1) + n6 = n) e0
        simpa [A] using e1
      exact universalStrictBetter_of_equivalent B
        (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 1) + (n5 + 1) = n))
          (linearCode (n3 - 2) (n6 + 1) (n5 + 1)))
        A
        (cast (congrArg Code (by omega : (n3 - 1) + n6 + (n5 + 1) = n))
          (linearCode (n3 - 1) n6 (n5 + 1)))
        (equivalent_symm eB) (equivalent_symm eA) h2'
    -- step 3: C' = B via the permuted 5→6 change
    have hstep3' : UniversalEqual
        (cast (congrArg Code (by omega : n5 + (n6 + 2) + (n3 - 2) = (n5 + 1) + (n6 + 1) + (n3 - 2)))
          (linearCode n5 (n6 + 2) (n3 - 2)))
        (linearCode (n5 + 1) (n6 + 1) (n3 - 2)) := by
      have hpar3' : SameParity (n5 + 1) (n6 + 2) (n3 - 2) :=
        same_parity_5p_6p2_3m2_of (by omega : 2 ≤ n3) hpar
      exact (linear_compare (n5 + 1) (n6 + 1) (n3 - 2) (by omega)).1 hpar3'
    have hstep3 : UniversalEqual C' B := by
      have h3' : UniversalEqual
          (cast (congrArg Code (by omega : n5 + (n6 + 2) + (n3 - 2) = n))
            (linearCode n5 (n6 + 2) (n3 - 2)))
          (cast (congrArg Code (by omega : (n5 + 1) + (n6 + 1) + (n3 - 2) = n))
            (linearCode (n5 + 1) (n6 + 1) (n3 - 2))) := by
        simpa using (universalEqual_of_cast (by omega : (n5 + 1) + (n6 + 1) + (n3 - 2) = n) hstep3')
      -- 3-cycle equivalences: (5,6,3) ↔ (3,5,6) = swap13 then swap23
      have e13 : Equivalent
          (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 1) + (n5 + 1) = n))
            (linearCode (n3 - 2) (n6 + 1) (n5 + 1)))
          (cast (congrArg Code (by omega : (n5 + 1) + (n6 + 1) + (n3 - 2) = n))
            (linearCode (n5 + 1) (n6 + 1) (n3 - 2))) := by
        have e0 : Equivalent
            (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 1) + (n5 + 1) = (n5 + 1) + (n6 + 1) + (n3 - 2)))
              (linearCode (n3 - 2) (n6 + 1) (n5 + 1)))
            (linearCode (n5 + 1) (n6 + 1) (n3 - 2)) :=
          linearCode_swap13_equiv (n5 + 1) (n6 + 1) (n3 - 2)
        have e1 := equivalent_of_cast (by omega : (n5 + 1) + (n6 + 1) + (n3 - 2) = n) e0
        simpa using e1
      have e23 : Equivalent
          (cast (congrArg Code (by omega : (n3 - 2) + (n5 + 1) + (n6 + 1) = n))
            (linearCode (n3 - 2) (n5 + 1) (n6 + 1)))
          (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 1) + (n5 + 1) = n))
            (linearCode (n3 - 2) (n6 + 1) (n5 + 1))) := by
        have e0 : Equivalent
            (cast (congrArg Code (by omega : (n3 - 2) + (n5 + 1) + (n6 + 1) = (n3 - 2) + (n6 + 1) + (n5 + 1)))
              (linearCode (n3 - 2) (n5 + 1) (n6 + 1)))
            (linearCode (n3 - 2) (n6 + 1) (n5 + 1)) :=
          linearCode_swap23_equiv (n3 - 2) (n6 + 1) (n5 + 1)
        have e1 := equivalent_of_cast (by omega : (n3 - 2) + (n6 + 1) + (n5 + 1) = n) e0
        simpa using e1
      have eBperm : Equivalent B
          (cast (congrArg Code (by omega : (n5 + 1) + (n6 + 1) + (n3 - 2) = n))
            (linearCode (n5 + 1) (n6 + 1) (n3 - 2))) := by
        simpa [B] using (equivalent_trans e23 e13)
      have e13' : Equivalent
          (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 2) + n5 = n))
            (linearCode (n3 - 2) (n6 + 2) n5))
          (cast (congrArg Code (by omega : n5 + (n6 + 2) + (n3 - 2) = n))
            (linearCode n5 (n6 + 2) (n3 - 2))) := by
        have e0 : Equivalent
            (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 2) + n5 = n5 + (n6 + 2) + (n3 - 2)))
              (linearCode (n3 - 2) (n6 + 2) n5))
            (linearCode n5 (n6 + 2) (n3 - 2)) :=
          linearCode_swap13_equiv n5 (n6 + 2) (n3 - 2)
        have e1 := equivalent_of_cast (by omega : n5 + (n6 + 2) + (n3 - 2) = n) e0
        simpa using e1
      have e23' : Equivalent
          (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 2) + n5 = n))
            (linearCode (n3 - 2) (n6 + 2) n5))
          C' := by
        have e0 : Equivalent
            (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 2) + n5 = (n3 - 2) + n5 + (n6 + 2)))
              (linearCode (n3 - 2) (n6 + 2) n5))
            (linearCode (n3 - 2) n5 (n6 + 2)) :=
          linearCode_swap23_equiv (n3 - 2) n5 (n6 + 2)
        have e1 := equivalent_of_cast (by omega : (n3 - 2) + n5 + (n6 + 2) = n) e0
        simpa [C'] using e1
      have eCperm : Equivalent C'
          (cast (congrArg Code (by omega : n5 + (n6 + 2) + (n3 - 2) = n))
            (linearCode n5 (n6 + 2) (n3 - 2))) := by
        exact equivalent_trans (equivalent_symm e23') e13'
      -- C' = X (h3' + eCperm), X = Bperm (eBperm) → C' = B
      have hX : UniversalEqual C'
          (cast (congrArg Code (by omega : (n5 + 1) + (n6 + 1) + (n3 - 2) = n))
            (linearCode (n5 + 1) (n6 + 1) (n3 - 2))) := by
        exact universalEqual_of_equiv_left (equivalent_symm eCperm) h3'
      have hXB : UniversalEqual
          (cast (congrArg Code (by omega : (n5 + 1) + (n6 + 1) + (n3 - 2) = n))
            (linearCode (n5 + 1) (n6 + 1) (n3 - 2))) B := by
        exact universalEqual_of_equivalent B (cast (congrArg Code (by omega : (n5 + 1) + (n6 + 1) + (n3 - 2) = n))
          (linearCode (n5 + 1) (n6 + 1) (n3 - 2))) eBperm
      exact universalEqual_trans hX hXB
    -- combine: λ_C' = λ_B > λ_A = λ_C
    exact universalStrictBetter_of_eq_left (universalStrictBetter_of_eq_right hstep3 hstep2) hA
  · rcases h2 with ⟨hpar, hn36, hn56m⟩
    -- step 1: A = C via the permuted 3→6 change (linearcompare-1, roles (3,6,5))
    have hpar1' : SameParity n3 (n6 + 1) n5 := ⟨hpar.1.trans hpar.2, hpar.2.symm⟩
    have hstep1' : UniversalEqual
        (cast (congrArg Code (by omega : (n3 - 1) + (n6 + 1) + n5 = n3 + n6 + n5))
          (linearCode (n3 - 1) (n6 + 1) n5))
        (linearCode n3 n6 n5) := by
      exact (linear_compare n3 n6 n5 hn3pos).1 hpar1'
    have hstep1 : UniversalEqual A2 C := by
      have h1' : UniversalEqual
          (cast (congrArg Code (by omega : (n3 - 1) + (n6 + 1) + n5 = n))
            (linearCode (n3 - 1) (n6 + 1) n5))
          (cast (congrArg Code (by omega : n3 + n6 + n5 = n))
            (linearCode n3 n6 n5)) := by
        simpa using (universalEqual_of_cast (by omega : n3 + n6 + n5 = n) hstep1')
      have eA2 : Equivalent
          (cast (congrArg Code (by omega : (n3 - 1) + (n6 + 1) + n5 = n))
            (linearCode (n3 - 1) (n6 + 1) n5)) A2 := by
        have e0 : Equivalent
            (cast (congrArg Code (by omega : (n3 - 1) + (n6 + 1) + n5 = (n3 - 1) + n5 + (n6 + 1)))
              (linearCode (n3 - 1) (n6 + 1) n5))
            (linearCode (n3 - 1) n5 (n6 + 1)) :=
          linearCode_swap23_equiv (n3 - 1) n5 (n6 + 1)
        have e1 := equivalent_of_cast (by omega : (n3 - 1) + n5 + (n6 + 1) = n) e0
        simpa [A2] using e1
      have eC2 : Equivalent
          (cast (congrArg Code (by omega : n3 + n6 + n5 = n))
            (linearCode n3 n6 n5)) C := by
        have e0 : Equivalent
            (cast (congrArg Code (by omega : n3 + n6 + n5 = n3 + n5 + n6))
              (linearCode n3 n6 n5))
            (linearCode n3 n5 n6) :=
          linearCode_swap23_equiv n3 n5 n6
        have e1 := equivalent_of_cast (by omega : n3 + n5 + n6 = n) e0
        simpa [C] using e1
      have h1'' : UniversalEqual A2
          (cast (congrArg Code (by omega : n3 + n6 + n5 = n)) (linearCode n3 n6 n5)) :=
        universalEqual_of_equiv_left eA2 h1'
      have hCeq : UniversalEqual
          (cast (congrArg Code (by omega : n3 + n6 + n5 = n)) (linearCode n3 n6 n5)) C :=
        universalEqual_symm (universalEqual_of_equivalent
          (cast (congrArg Code (by omega : n3 + n6 + n5 = n)) (linearCode n3 n6 n5)) C eC2)
      exact universalEqual_trans h1'' hCeq
    -- step 2: C' > A2 via the permuted 3→6 change (linearcompare-3, roles (3,6,5))
    have hpar3 : SameParity ((n3 - 1) - 1) (n6 + 1) n5 := by
      simpa [Nat.sub_sub] using (same_parity_3m2_6p_5_of (by omega : 2 ≤ n3) hpar)
    have hstep2' : UniversalStrictBetter
        (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 2) + n5 = (n3 - 1) + (n6 + 1) + n5))
          (linearCode (n3 - 2) (n6 + 2) n5))
        (linearCode (n3 - 1) (n6 + 1) n5) := by
      have hcmp := (linear_compare (n3 - 1) (n6 + 1) n5 (by omega : n3 - 1 > 0)).2.2
        (by omega : n6 + 1 ≤ n3 - 1) (by omega : n6 + 1 ≤ n5) hpar3
      exact hcmp.2 (by omega : n3 - 1 > n6 + 2)
    have hstep2 : UniversalStrictBetter C' A2 := by
      have h2' : UniversalStrictBetter
          (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 2) + n5 = n))
            (linearCode (n3 - 2) (n6 + 2) n5))
          (cast (congrArg Code (by omega : (n3 - 1) + (n6 + 1) + n5 = n))
            (linearCode (n3 - 1) (n6 + 1) n5)) := by
        simpa using (universalStrictBetter_of_cast (by omega : (n3 - 1) + (n6 + 1) + n5 = n) hstep2')
      have eC' : Equivalent
          (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 2) + n5 = n))
            (linearCode (n3 - 2) (n6 + 2) n5)) C' := by
        have e0 : Equivalent
            (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 2) + n5 = (n3 - 2) + n5 + (n6 + 2)))
              (linearCode (n3 - 2) (n6 + 2) n5))
            (linearCode (n3 - 2) n5 (n6 + 2)) :=
          linearCode_swap23_equiv (n3 - 2) n5 (n6 + 2)
        have e1 := equivalent_of_cast (by omega : (n3 - 2) + n5 + (n6 + 2) = n) e0
        simpa [C'] using e1
      have eA2 : Equivalent
          (cast (congrArg Code (by omega : (n3 - 1) + (n6 + 1) + n5 = n))
            (linearCode (n3 - 1) (n6 + 1) n5)) A2 := by
        have e0 : Equivalent
            (cast (congrArg Code (by omega : (n3 - 1) + (n6 + 1) + n5 = (n3 - 1) + n5 + (n6 + 1)))
              (linearCode (n3 - 1) (n6 + 1) n5))
            (linearCode (n3 - 1) n5 (n6 + 1)) :=
          linearCode_swap23_equiv (n3 - 1) n5 (n6 + 1)
        have e1 := equivalent_of_cast (by omega : (n3 - 1) + n5 + (n6 + 1) = n) e0
        simpa [A2] using e1
      exact universalStrictBetter_of_equivalent C'
        (cast (congrArg Code (by omega : (n3 - 2) + (n6 + 2) + n5 = n))
          (linearCode (n3 - 2) (n6 + 2) n5))
        A2
        (cast (congrArg Code (by omega : (n3 - 1) + (n6 + 1) + n5 = n))
          (linearCode (n3 - 1) (n6 + 1) n5))
        (equivalent_symm eC') (equivalent_symm eA2) h2'
    -- combine: λ_C' > λ_A = λ_C
    exact universalStrictBetter_of_eq_left hstep2 hstep1
end N4Code
