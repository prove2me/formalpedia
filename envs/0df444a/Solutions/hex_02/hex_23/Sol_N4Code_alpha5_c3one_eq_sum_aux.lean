-- Prove2me | solution 1 for N4Code.alpha5_c3one_eq_sum_aux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:57:16.370245+00:00
-- url     : https://prove2.me/submissions/1df71c90-073c-401b-afb6-fa5408178fa7

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_23.hex_fb.Thm_N4Code_colVal_col1
import Theorems.hex_bd.hex_9d.Thm_N4Code_Y5_iff_weights_c3one
import Theorems.hex_e6.hex_73.Thm_N4Code_count_words_htrue_weights_1356_w3
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (i w3v : ℕ)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 1)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (_htotal : totalCounts C {1, 3, 5, 6} = n)
    (hdist : ∀ y : Word n, Y5 C t y → (dCode C y = i ↔ w_i C 3 y = w3v))
    (hcond : ∀ y : Word n, Y5 C t y → w_i C 3 y = w3v →
      Y5WeightCondC3one C w3v (w_i C 1 y) (w_i C 5 y) (w_i C 6 y))
    (hcond' : ∀ y : Word n, y t = true → w_i C 3 y = w3v →
      Y5WeightCondC3one C w3v (w_i C 1 y) (w_i C 5 y) (w_i C 6 y) → Y5 C t y) :
    alpha5 C t i =
      ∑ w1 ∈ Finset.Icc 1 (count C 1),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if Y5WeightCondC3one C w3v w1 w5 w6 then
              Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) w5 *
                Nat.choose (count C 6) w6
            else 0 := by
  unfold alpha5
  let F : ℕ × ℕ × ℕ → Finset (Word n) := fun w =>
    (Finset.univ : Finset (Word n)).filter
      fun y => y t = true ∧ w_i C 3 y = w3v ∧ w_i C 1 y = w.1 ∧
        w_i C 5 y = w.2.1 ∧ w_i C 6 y = w.2.2
  let S : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 (count C 1)) ×ˢ ((Finset.Icc 0 (count C 5)) ×ˢ (Finset.Icc 0 (count C 6)))
  let W : Finset (ℕ × ℕ × ℕ) := S.filter fun w => Y5WeightCondC3one C w3v w.1 w.2.1 w.2.2
  have hA : (Finset.univ.filter fun y : Word n => Y5 C t y ∧ dCode C y = i) =
      Finset.univ.filter fun y : Word n => Y5 C t y ∧ w_i C 3 y = w3v := by
    ext y
    constructor
    · intro hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨(Finset.mem_filter.mp hy).2.1,
        (hdist y (Finset.mem_filter.mp hy).2.1).1 (Finset.mem_filter.mp hy).2.2⟩⟩
    · intro hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨(Finset.mem_filter.mp hy).2.1,
        (hdist y (Finset.mem_filter.mp hy).2.1).2 (Finset.mem_filter.mp hy).2.2⟩⟩
  have hB : (Finset.univ.filter fun y : Word n => Y5 C t y ∧ w_i C 3 y = w3v) = W.biUnion F := by
    ext y
    constructor
    · intro hy
      have hy5 : Y5 C t y := (Finset.mem_filter.mp hy).2.1
      have hw3 : w_i C 3 y = w3v := (Finset.mem_filter.mp hy).2.2
      have hc := (Y5_iff_weights_c3one C t y htypes hcol h3 hpar36 hpar53).1 hy5
      have hcondw : Y5WeightCondC3one C w3v (w_i C 1 y) (w_i C 5 y) (w_i C 6 y) := hcond y hy5 hw3
      have hw1le : w_i C 1 y ≤ count C 1 := w_i_le_count C 1 y
      have hw5le : w_i C 5 y ≤ count C 5 := w_i_le_count C 5 y
      have hw6le : w_i C 6 y ≤ count C 6 := w_i_le_count C 6 y
      have hmem1 : t ∈ onesOn (fiber C 1) y :=
        Finset.mem_filter.mpr ⟨by simp [fiber, hcol, colVal_col1], hc.1⟩
      have hc1 : 1 ≤ (onesOn (fiber C 1) y).card := Finset.card_pos.mpr ⟨t, hmem1⟩
      have hw1pos : 1 ≤ w_i C 1 y := by
        rw [← w_i_eq_card_onesOn] at hc1
        exact hc1
      refine Finset.mem_biUnion.mpr ⟨(w_i C 1 y, (w_i C 5 y, w_i C 6 y)), ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, hcondw⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hw1pos, hw1le⟩, ?_⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hw5le⟩,
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, hw6le⟩⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
        exact ⟨hc.1, hw3, rfl, rfl, rfl⟩
    · intro hy
      rcases Finset.mem_biUnion.mp hy with ⟨w, hw, hyw⟩
      have hcondw : Y5WeightCondC3one C w3v w.1 w.2.1 w.2.2 := (Finset.mem_filter.mp hw).2
      have hywf := (Finset.mem_filter.mp hyw).2
      have hyt : y t = true := hywf.1
      have hw3 : w_i C 3 y = w3v := hywf.2.1
      have hw1 : w_i C 1 y = w.1 := hywf.2.2.1
      have hw5 : w_i C 5 y = w.2.1 := hywf.2.2.2.1
      have hw6 : w_i C 6 y = w.2.2 := hywf.2.2.2.2
      have hcondw' : Y5WeightCondC3one C w3v (w_i C 1 y) (w_i C 5 y) (w_i C 6 y) := by
        simpa [← hw1, ← hw5, ← hw6] using hcondw
      have hy5 : Y5 C t y := hcond' y hyt hw3 hcondw'
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨hy5, hw3⟩⟩
  rw [hA, hB]
  have hdisj : ((W : Set (ℕ × ℕ × ℕ))).PairwiseDisjoint F := by
    intro a ha b hb hab
    change Disjoint (F a) (F b)
    rw [Finset.disjoint_left]
    intro y hya hyb
    have ha' := (Finset.mem_filter.mp hya).2
    have hb' := (Finset.mem_filter.mp hyb).2
    have h1 : a.1 = b.1 := ha'.2.2.1.symm.trans hb'.2.2.1
    have h5 : a.2.1 = b.2.1 := ha'.2.2.2.1.symm.trans hb'.2.2.2.1
    have h6 : a.2.2 = b.2.2 := ha'.2.2.2.2.symm.trans hb'.2.2.2.2
    exact hab (Prod.ext h1 (Prod.ext h5 h6))
  rw [Finset.card_biUnion hdisj]
  simp [W, S, F, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro w1 hw1
  apply Finset.sum_congr rfl
  intro w5 hw5
  apply Finset.sum_congr rfl
  intro w6 hw6
  by_cases hcondw : Y5WeightCondC3one C w3v w1 w5 w6
  · rw [if_pos hcondw, if_pos hcondw]
    have hw1pos : 1 ≤ w1 := (Finset.mem_Icc.mp hw1).1
    have hc3w : Nat.choose (count C 3) w3v = 1 := by
      have hw3le : w3v ≤ 1 := hcondw.1
      rw [h3]
      by_cases hz : w3v = 0
      · rw [hz]
        rfl
      · have hz' : w3v = 1 := by omega
        rw [hz']
        rfl
    have hcnt := count_words_htrue_weights_1356_w3 C htypes t hcol w1 w3v w5 w6 hw1pos
    -- hcnt : (F (w1, (w5, w6))).card = C(c1−1,w1−1)·C(c3,w3v)·C(c5,w5)·C(c6,w6)
    rw [show Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) w5 *
        Nat.choose (count C 6) w6 = Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 3) w3v *
          Nat.choose (count C 5) w5 * Nat.choose (count C 6) w6 by
        rw [hc3w]
        ring]
    simpa [F, and_comm, and_left_comm, and_assoc] using hcnt
  · rw [if_neg hcondw, if_neg hcondw]
end N4Code
