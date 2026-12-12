-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.harnack_perron_minoration_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:57:42.335271+00:00
-- url     : https://prove2.me/submissions/793850f3-6eca-4d09-a81c-b57bd731dea1

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964
import Theorems.hex_39.hex_00.Thm_SpatialZ2GibbsBridgeV2_mul_pair_swap
import Theorems.hex_c7.hex_2e.Thm_SpatialZ2GibbsBridgeV2_normSq_nonneg
import Theorems.hex_e3.hex_68.Thm_SpatialZ2GibbsBridgeV2_sq_nonneg
import Theorems.hex_62.hex_88.Thm_SpatialZ2GibbsBridgeV2_sumRange_congr
import Theorems.hex_be.hex_71.Thm_SpatialZ2GibbsBridgeV2_sumRange_const
import Theorems.hex_2f.hex_a3.Thm_SpatialZ2GibbsBridgeV2_sumRange_le
import Theorems.hex_5f.hex_27.Thm_SpatialZ2GibbsBridgeV2_sumRange_mul_left
import Theorems.hex_2b.hex_f8.Thm_SpatialZ2GibbsBridgeV2_sumRange_ones_sq
import Theorems.hex_0e.hex_29.Thm_SpatialZ2GibbsBridgeV2_sumRange_swap
import Theorems.hex_58.hex_1e.Thm_SpatialZ2GibbsBridgeV2_universal_cauchy_schwarz_sq

open SpatialZ2GibbsBridgeV2

theorem solution (d : Nat) (hd : 0 < d) (K : Nat → Nat → Int)
    (om : Nat → Int) (lam m Mmax : Int)
    (hm : 0 < m)
    (hBounds : ∀ i j, i < d → j < d → m ≤ K i j ∧ K i j ≤ Mmax)
    (hOmPos : ∀ i, i < d → 0 < om i)
    (hEig : ∀ i, i < d → matVec d K om i = lam * om i) :
    d * m ≤ lam ∧
    (∀ i j, i < d → j < d → m * lam * om i * om j ≤ Mmax * Mmax * normSq d om) ∧
    (∀ i j, i < d → j < d → 0 ≤ Mmax * Mmax * normSq d om * K i j - m * m * lam * om i * om j) := by
  have hm0 : 0 ≤ m := by omega
  have hSumOmPos : 0 < sumRange d om := by
    clear hm hBounds hEig
    induction d with
    | zero => cases hd
    | succ d ih =>
      simp only [sumRange]
      have hd1 := hOmPos d (Nat.lt_succ_self d)
      cases d with
      | zero => simp [sumRange]; omega
      | succ d' =>
        have ih1 := ih (Nat.succ_pos d') (fun i hi => hOmPos i (Nat.lt_succ_of_lt hi))
        omega
  have hLamLower : (d : Int) * m * sumRange d om ≤ lam * sumRange d om := by
    have hL : sumRange d (fun i => lam * om i) = lam * sumRange d om := sumRange_mul_left d lam om
    have hS : sumRange d (fun i => lam * om i) = sumRange d (fun i => sumRange d (fun j => K i j * om j)) := by
      apply sumRange_congr; intro i hi
      exact (hEig i hi).symm
    have hLB : sumRange d (fun j => ((d : Int) * m) * om j) ≤
        sumRange d (fun j => sumRange d (fun i => K i j * om j)) := by
      apply sumRange_le; intro j hj
      rw [Int.mul_assoc (d : Int) m (om j), ← sumRange_const d (m * om j)]
      apply sumRange_le; intro i hi
      have hoj : 0 ≤ om j := by have := hOmPos j hj; omega
      exact Int.mul_le_mul_of_nonneg_right (hBounds i j hi hj).1 hoj
    rw [sumRange_swap, ← hS, hL, sumRange_mul_left] at hLB
    exact hLB
  have hDmLeLam : (d : Int) * m ≤ lam := by
    by_cases hOk : (d : Int) * m ≤ lam
    · exact hOk
    · have hGt : lam < (d : Int) * m := by omega
      have hDiff : 0 < (d : Int) * m - lam := by omega
      have hProdPos : 0 < ((d : Int) * m - lam) * sumRange d om := Int.mul_pos hDiff hSumOmPos
      rw [Int.sub_mul] at hProdPos
      omega
  have hSumSq : sumRange d om * sumRange d om ≤ (d : Int) * normSq d om := by
    have h1 := universal_cauchy_schwarz_sq d (fun _ => 1) om
    have hDot1 : dot d (fun _ => 1) om = sumRange d om := by
      simp only [dot]
      apply sumRange_congr; intro i _; exact Int.one_mul (om i)
    have hNorm1 : normSq d (fun _ => 1) = (d : Int) := sumRange_ones_sq d
    rw [hDot1, hNorm1] at h1
    exact h1
  have hLamOmUpper : ∀ i, i < d → lam * om i ≤ Mmax * sumRange d om := by
    intro i hi
    rw [← hEig i hi]
    simp only [matVec]
    rw [← sumRange_mul_left]
    apply sumRange_le; intro j hj
    have hoj : 0 ≤ om j := by have := hOmPos j hj; omega
    exact Int.mul_le_mul_of_nonneg_right (hBounds i j hi hj).2 hoj
  have hHarnack : ∀ i j, i < d → j < d →
      m * lam * om i * om j ≤ Mmax * Mmax * normSq d om := by
    intro i j hi hj
    have hdPos : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
    have hdmPos : 0 < (d : Int) * m := Int.mul_pos hdPos hm
    have ha := hLamOmUpper i hi
    have hb := hLamOmUpper j hj
    have ha0 : 0 ≤ lam * om i := Int.mul_nonneg (by omega) (by have := hOmPos i hi; omega)
    have hb0 : 0 ≤ Mmax * sumRange d om := by
      have hM0 : 0 ≤ Mmax := by have := hBounds i j hi hj; omega
      exact Int.mul_nonneg hM0 (by omega)
    have hProd : (lam * om i) * (lam * om j) ≤ (Mmax * sumRange d om) * (Mmax * sumRange d om) := by
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_left hb ha0) (Int.mul_le_mul_of_nonneg_right ha hb0)
    have hRhs : (Mmax * sumRange d om) * (Mmax * sumRange d om) ≤
        Mmax * Mmax * ((d : Int) * normSq d om) := by
      have hMM : 0 ≤ Mmax * Mmax := sq_nonneg Mmax
      have heq : (Mmax * sumRange d om) * (Mmax * sumRange d om) =
          Mmax * Mmax * (sumRange d om * sumRange d om) :=
        mul_pair_swap Mmax (sumRange d om) Mmax (sumRange d om)
      rw [heq]
      exact Int.mul_le_mul_of_nonneg_left hSumSq hMM
    have hStep : ((d : Int) * m) * (lam * om i * om j) ≤ lam * (lam * om i * om j) := by
      have hoij : 0 ≤ lam * om i * om j :=
        Int.mul_nonneg ha0 (by have := hOmPos j hj; omega)
      exact Int.mul_le_mul_of_nonneg_right hDmLeLam hoij
    have hLhsEq : lam * (lam * om i * om j) = (lam * om i) * (lam * om j) := by
      rw [← Int.mul_assoc lam (lam * om i) (om j), Int.mul_comm lam (lam * om i),
          ← Int.mul_assoc (lam * om i) lam (om j), Int.mul_assoc (lam * om i) lam (om j)]
    have hCombined : (d : Int) * (m * lam * om i * om j) ≤ (d : Int) * (Mmax * Mmax * normSq d om) := by
      have h1 : (d : Int) * (m * lam * om i * om j) = ((d : Int) * m) * (lam * om i * om j) := by
        rw [Int.mul_assoc m lam (om i), Int.mul_assoc m (lam * om i) (om j),
            ← Int.mul_assoc (d : Int) m (lam * om i * om j)]
      have h2 : Mmax * Mmax * ((d : Int) * normSq d om) = (d : Int) * (Mmax * Mmax * normSq d om) := by
        rw [Int.mul_comm (Mmax * Mmax) ((d : Int) * normSq d om),
            Int.mul_assoc (d : Int) (normSq d om) (Mmax * Mmax),
            Int.mul_comm (normSq d om) (Mmax * Mmax)]
      rw [h1, ← h2]
      exact Int.le_trans hStep (hLhsEq ▸ Int.le_trans hProd hRhs)
    by_cases hOk2 : m * lam * om i * om j ≤ Mmax * Mmax * normSq d om
    · exact hOk2
    · have hLt : Mmax * Mmax * normSq d om < m * lam * om i * om j := by omega
      have hDiff : 0 < m * lam * om i * om j - Mmax * Mmax * normSq d om := by omega
      have hPos : 0 < (d : Int) * (m * lam * om i * om j - Mmax * Mmax * normSq d om) :=
        Int.mul_pos hdPos hDiff
      rw [Int.mul_sub] at hPos
      omega
  refine ⟨hDmLeLam, hHarnack, ?_⟩
  intro i j hi hj
  have hH := hHarnack i j hi hj
  have hK := (hBounds i j hi hj).1
  have hMMn : 0 ≤ Mmax * Mmax * normSq d om :=
    Int.mul_nonneg (sq_nonneg Mmax) (normSq_nonneg d om)
  have h1 : m * (Mmax * Mmax * normSq d om) ≤ K i j * (Mmax * Mmax * normSq d om) :=
    Int.mul_le_mul_of_nonneg_right hK hMMn
  have h2 : m * (m * lam * om i * om j) ≤ m * (Mmax * Mmax * normSq d om) :=
    Int.mul_le_mul_of_nonneg_left hH hm0
  have h1c : K i j * (Mmax * Mmax * normSq d om) = Mmax * Mmax * normSq d om * K i j :=
    Int.mul_comm _ _
  have h2c : m * (m * lam * om i * om j) = m * m * lam * om i * om j := by
    rw [← Int.mul_assoc m (m * lam * om i) (om j),
        ← Int.mul_assoc m (m * lam) (om i),
        ← Int.mul_assoc m m lam]
  have h3 := Int.le_trans h2 h1
  rw [h1c, h2c] at h3
  omega
