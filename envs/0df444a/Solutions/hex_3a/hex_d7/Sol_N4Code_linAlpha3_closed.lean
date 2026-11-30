-- Prove2me | solution 1 for N4Code.linAlpha3_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:40:28.716224+00:00
-- url     : https://prove2.me/submissions/15bdaafc-d583-4f18-b881-d65b5929b4fe

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_b4.hex_d1.Thm_N4Code_linear_dRow0
import Theorems.hex_83.hex_8e.Thm_N4Code_linear_dRow1
import Theorems.hex_67.hex_38.Thm_N4Code_linear_dRow2
import Theorems.hex_3c.hex_1e.Thm_N4Code_linear_dRow3
import Theorems.hex_96.hex_77.Thm_N4Code_lin_dCode_eq_min
import Theorems.hex_1d.hex_fa.Thm_N4Code_linear_count_words
import Theorems.hex_0a.hex_5a.Thm_P2M_N4Code_linY3_true_iff__d6e9ba8ddd88
import Theorems.hex_bf.hex_43.Thm_N4Code_linAlpha3_eq_two_mul

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 d k m : ℕ} (hn3 : 0 < n3)
    (hpar : Even (n5 + n6)) (hk : n5 + n6 = 2 * k) (hm : n3 + n6 = 2 * m + 1)
    (hge : 2 * (d + 1) ≥ n3 + n5) (hn56 : n5 ≤ n6) (hn53 : n5 ≤ n3)
    (hmd : m ≤ d + 1) (hln : d + 1 ≤ n5 + m) (hkd : k ≤ d) :
    linAlpha3 (linearCode n3 n5 n6) ⟨0, by omega⟩ (d + 1) =
      2 * (∑ w5 ∈ Finset.Icc (d + 1 - m) (n5 + m - (d + 1)),
        Nat.choose (n3 - 1) (d - k) *
          (Nat.choose n5 w5 * Nat.choose n6 (k - w5))) := by
  have hkdiv : (n5 + n6) / 2 = k := by
    rw [hk, Nat.mul_div_right k (by decide : 0 < 2)]
  rw [linAlpha3_eq_two_mul (d + 1) hn3]
  -- decompose the Y3-with-`y 0 = true` filter over the w5 range
  have hrange (y : Word (n3 + n5 + n6))
      (hw : 2 * w_i (linearCode n3 n5 n6) 5 y ≥ 2 * (d + 1) - n3 - n6 ∧
        2 * w_i (linearCode n3 n5 n6) 5 y ≤ n3 + 2 * n5 + n6 - 2 * (d + 1)) :
      d + 1 - m ≤ w_i (linearCode n3 n5 n6) 5 y ∧
        w_i (linearCode n3 n5 n6) 5 y ≤ n5 + m - (d + 1) := by
    constructor <;> omega
  have hfilter :
      (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
        linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y ∧
        dCode (linearCode n3 n5 n6) y = d + 1 ∧ y ⟨0, by omega⟩ = true) =
      Finset.biUnion (Finset.Icc (d + 1 - m) (n5 + m - (d + 1))) fun w5 =>
        Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
          w_i (linearCode n3 n5 n6) 3 y = d + 1 - k ∧
            w_i (linearCode n3 n5 n6) 5 y = w5 ∧
            w_i (linearCode n3 n5 n6) 6 y = k - w5 ∧
            y ⟨0, by omega⟩ = true := by
    ext y
    constructor
    · intro hy
      rcases (Finset.mem_filter.mp hy).2 with ⟨hY, hd, hyt⟩
      have hw := (linY3_true_iff' y hn3 hpar hyt hd hge hn56).1 hY
      have hr := hrange y ⟨hw.2.2.1, hw.2.2.2⟩
      refine Finset.mem_biUnion.mpr ⟨w_i (linearCode n3 n5 n6) 5 y, ?_, ?_⟩
      · exact Finset.mem_Icc.mpr hr
      · have hw3 : w_i (linearCode n3 n5 n6) 3 y = d + 1 - k := by
          simpa [hkdiv] using hw.1
        have hw6 : w_i (linearCode n3 n5 n6) 6 y = k - w_i (linearCode n3 n5 n6) 5 y := by
          simpa [hkdiv] using hw.2.1
        exact Finset.mem_filter.mpr ⟨by simp, ⟨hw3, rfl, hw6, hyt⟩⟩
    · intro hy
      rcases Finset.mem_biUnion.mp hy with ⟨w5, hw5, hyw⟩
      rcases (Finset.mem_filter.mp hyw).2 with ⟨hw3, hw5eq, hw6, hyt⟩
      have hd : dCode (linearCode n3 n5 n6) y = d + 1 := by
        have hw3C : w_i (linearCode n3 n5 n6) 3 y = d + 1 - k := hw3
        have hw5C : w_i (linearCode n3 n5 n6) 5 y = w5 := hw5eq
        have hw6C : w_i (linearCode n3 n5 n6) 6 y = k - w5 := hw6
        have hw5k : w5 ≤ k := by
          have hw5u : w5 ≤ n5 + m - (d + 1) := (Finset.mem_Icc.mp hw5).2
          have huk : n5 + m - (d + 1) ≤ k := by
            have h1 : n5 + 2 * m - 2 * (d + 1) ≤ n6 := by omega
            have h1' : 2 * (n5 + m) - 2 * (d + 1) ≤ n5 + n6 := by omega
            have h1'' : n5 + m - (d + 1) ≤ k := by
              rw [hk] at h1'
              omega
            exact h1''
          omega
        have hw5le5 : w5 ≤ n5 := by
          have hw5u : w5 ≤ n5 + m - (d + 1) := (Finset.mem_Icc.mp hw5).2
          have hmd' : m ≤ d + 1 := hmd
          omega
        have hk6le : k - w5 ≤ n6 := by
          have hkn6 : k ≤ n6 := by omega
          omega
        have hd0 : dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y = d + 1 := by
          change dRow (linearCode n3 n5 n6) ⟨0, by omega⟩ y = d + 1
          have hdr : dRow (linearCode n3 n5 n6) ⟨0, by omega⟩ y =
              w_i (linearCode n3 n5 n6) 3 y + w_i (linearCode n3 n5 n6) 5 y +
                w_i (linearCode n3 n5 n6) 6 y := by
            simpa using (linear_dRow0 (n3 := n3) (n5 := n5) (n6 := n6) y)
          rw [hdr, hw3C, hw5C, hw6C]
          omega
        have hd1 : dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y = d + 1 := by
          change dRow (linearCode n3 n5 n6) ⟨1, by omega⟩ y = d + 1
          have hdr : dRow (linearCode n3 n5 n6) ⟨1, by omega⟩ y =
              w_i (linearCode n3 n5 n6) 3 y + (n5 - w_i (linearCode n3 n5 n6) 5 y) +
                (n6 - w_i (linearCode n3 n5 n6) 6 y) := by
            simpa using (linear_dRow1 (n3 := n3) (n5 := n5) (n6 := n6) y)
          rw [hdr, hw3C, hw5C, hw6C]
          omega
        have hd2 : d + 1 ≤ dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y := by
          have hw5g : d + 1 - m ≤ w5 := (Finset.mem_Icc.mp hw5).1
          have hd2' : dRow (linearCode n3 n5 n6) ⟨2, by omega⟩ y =
              (n3 - w_i (linearCode n3 n5 n6) 3 y) +
                w_i (linearCode n3 n5 n6) 5 y +
                  (n6 - w_i (linearCode n3 n5 n6) 6 y) := by
            simpa using (linear_dRow2 (n3 := n3) (n5 := n5) (n6 := n6) y)
          rw [hd2', hw3C, hw5C, hw6C]
          omega
        have hd3 : d + 1 ≤ dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y := by
          have hw5u : w5 ≤ n5 + m - (d + 1) := (Finset.mem_Icc.mp hw5).2
          have hd3' : dRow (linearCode n3 n5 n6) ⟨3, by omega⟩ y =
              (n3 - w_i (linearCode n3 n5 n6) 3 y) +
                (n5 - w_i (linearCode n3 n5 n6) 5 y) +
                  w_i (linearCode n3 n5 n6) 6 y := by
            simpa using (linear_dRow3 (n3 := n3) (n5 := n5) (n6 := n6) y)
          rw [hd3', hw3C, hw5C, hw6C]
          omega
        have hO : linO (linearCode n3 n5 n6) y = d + 1 := by
          have hmin : min (dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y)
              (dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y) = d + 1 := by
            rw [hd0, min_eq_left hd3]
          change min (dRow (linearCode n3 n5 n6) ⟨0, by decide⟩ y)
              (dRow (linearCode n3 n5 n6) ⟨3, by decide⟩ y) = d + 1
          exact hmin
        have hP : linP (linearCode n3 n5 n6) y = d + 1 := by
          have hmin : min (dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y)
              (dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y) = d + 1 := by
            rw [hd1, min_eq_left hd2]
          change min (dRow (linearCode n3 n5 n6) ⟨1, by decide⟩ y)
              (dRow (linearCode n3 n5 n6) ⟨2, by decide⟩ y) = d + 1
          exact hmin
        rw [lin_dCode_eq_min (linearCode n3 n5 n6) y, hO, hP]
        omega
      have hY : linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y := by
        apply (linY3_true_iff' y hn3 hpar hyt hd hge hn56).2
        constructor
        · simpa [hkdiv] using hw3
        · constructor
          · simpa [hkdiv, hw5eq] using hw6
          · constructor
            · have hw5ge : d + 1 - m ≤ w5 := (Finset.mem_Icc.mp hw5).1
              have hw5ge' : 2 * w_i (linearCode n3 n5 n6) 5 y ≥ 2 * (d + 1) - n3 - n6 := by
                have hmm : 2 * (d + 1) - n3 - n6 = 2 * (d + 1) - (2 * m + 1) := by omega
                rw [hmm]
                omega
              exact hw5ge'
            · have hw5le : w5 ≤ n5 + m - (d + 1) := (Finset.mem_Icc.mp hw5).2
              have hw5le' : 2 * w_i (linearCode n3 n5 n6) 5 y ≤
                  n3 + 2 * n5 + n6 - 2 * (d + 1) := by
                have hmm : n3 + 2 * n5 + n6 - 2 * (d + 1) =
                    (2 * m + 1) + 2 * n5 - 2 * (d + 1) := by omega
                rw [hmm]
                omega
              exact hw5le'
      exact Finset.mem_filter.mpr ⟨by simp, ⟨hY, hd, hyt⟩⟩
  have hdisj : ((Finset.Icc (d + 1 - m) (n5 + m - (d + 1)) : Set ℕ).PairwiseDisjoint fun w5 =>
      Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
        w_i (linearCode n3 n5 n6) 3 y = d + 1 - k ∧
        w_i (linearCode n3 n5 n6) 5 y = w5 ∧
        w_i (linearCode n3 n5 n6) 6 y = k - w5 ∧
        y ⟨0, by omega⟩ = true) := by
    intro a ha b hb hab
    change Disjoint
      (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
        w_i (linearCode n3 n5 n6) 3 y = d + 1 - k ∧
          w_i (linearCode n3 n5 n6) 5 y = a ∧
          w_i (linearCode n3 n5 n6) 6 y = k - a ∧ y ⟨0, by omega⟩ = true)
      (Finset.univ.filter fun y : Word (n3 + n5 + n6) =>
        w_i (linearCode n3 n5 n6) 3 y = d + 1 - k ∧
          w_i (linearCode n3 n5 n6) 5 y = b ∧
          w_i (linearCode n3 n5 n6) 6 y = k - b ∧ y ⟨0, by omega⟩ = true)
    rw [Finset.disjoint_left]
    intro y hya hyb
    have hwa : w_i (linearCode n3 n5 n6) 5 y = a :=
      (Finset.mem_filter.mp hya).2.2.1
    have hwb : w_i (linearCode n3 n5 n6) 5 y = b :=
      (Finset.mem_filter.mp hyb).2.2.1
    exact hab (hwa.symm.trans hwb)
  rw [hfilter, Finset.card_biUnion hdisj]
  -- each subfilter has the binomial count
  apply congrArg (fun x : ℕ => 2 * x)
  apply Finset.sum_congr rfl
  intro w5 hw5
  have hw5le5 : w5 ≤ n5 := by
    have hw5u : w5 ≤ n5 + m - (d + 1) := (Finset.mem_Icc.mp hw5).2
    omega
  have hk3 : 1 ≤ d + 1 - k := by omega
  have hk6 : k - w5 ≤ n6 := by omega
  have hfilter' : (Finset.univ.filter (fun y : Word (n3 + n5 + n6) =>
      y ⟨0, by omega⟩ = true ∧ w_i (linearCode n3 n5 n6) 3 y = d + 1 - k ∧
        w_i (linearCode n3 n5 n6) 5 y = w5 ∧
        w_i (linearCode n3 n5 n6) 6 y = k - w5)) =
      (Finset.univ.filter (fun y : Word (n3 + n5 + n6) =>
        w_i (linearCode n3 n5 n6) 3 y = d + 1 - k ∧
          w_i (linearCode n3 n5 n6) 5 y = w5 ∧
          w_i (linearCode n3 n5 n6) 6 y = k - w5 ∧ y ⟨0, by omega⟩ = true)) := by
    ext y
    simp
    tauto
  rw [← congrArg Finset.card hfilter']
  rw [linear_count_words n3 n5 n6 (d + 1 - k) w5 (k - w5) hn3 hk3]
  have : d + 1 - k - 1 = d - k := by omega
  rw [this]
  ac_rfl
end N4Code
