-- Prove2me | solution 1 for N4Code.alpha5_c3zero_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:12.681734+00:00
-- url     : https://prove2.me/submissions/c026b84e-75a6-428a-be87-31dc1fa001ab

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_23.hex_fb.Thm_N4Code_colVal_col1
import Theorems.hex_8c.hex_22.Thm_N4Code_class1_alpha5_dist_eq_threshold
import Theorems.hex_f1.hex_cf.Thm_N4Code_Y5_iff_weights_c3zero
import Theorems.hex_75.hex_1d.Thm_N4Code_count_words_htrue_weights_1356
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn
import Theorems.hex_33.hex_92.Thm_N4Code_w_i_le_count


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 0)
    (htotal : totalCounts C {1, 3, 5, 6} = n) :
    alpha5 C t ((n - 1) / 2) =
      ∑ w1 ∈ Finset.Icc 1 (count C 1),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if Y5WeightCondC3zero C w1 w5 w6 then
              Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) w5 *
                Nat.choose (count C 6) w6
            else 0 := by
  unfold alpha5
  let F : ℕ × ℕ × ℕ → Finset (Word n) := fun w =>
    (Finset.univ : Finset (Word n)).filter
      fun y => y t = true ∧ w_i C 1 y = w.1 ∧ w_i C 5 y = w.2.1 ∧ w_i C 6 y = w.2.2
  let S : Finset (ℕ × ℕ × ℕ) :=
    (Finset.Icc 1 (count C 1)) ×ˢ ((Finset.Icc 0 (count C 5)) ×ˢ (Finset.Icc 0 (count C 6)))
  let W : Finset (ℕ × ℕ × ℕ) := S.filter fun w => Y5WeightCondC3zero C w.1 w.2.1 w.2.2
  have hdist : ∀ y : Word n, Y5 C t y → dCode C y = (n - 1) / 2 :=
    fun y hy => class1_alpha5_dist_eq_threshold C t htypes hcol h3 htotal y hy
  have hA : (Finset.univ.filter fun y : Word n => Y5 C t y ∧ dCode C y = (n - 1) / 2) =
      Finset.univ.filter fun y : Word n => Y5 C t y := by
    ext y
    constructor
    · intro hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.1⟩
    · intro hy
      have hy5 : Y5 C t y := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, ⟨hy5, hdist y hy5⟩⟩
  have hB : (Finset.univ.filter fun y : Word n => Y5 C t y) = W.biUnion F := by
    ext y
    constructor
    · intro hy
      have hy5 : Y5 C t y := (Finset.mem_filter.mp hy).2
      have hc := (Y5_iff_weights_c3zero C t y htypes hcol h3).1 hy5
      have hcond : Y5WeightCondC3zero C (w_i C 1 y) (w_i C 5 y) (w_i C 6 y) := hc.2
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
      · refine Finset.mem_filter.mpr ⟨?_, hcond⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hw1pos, hw1le⟩, ?_⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hw5le⟩,
          Finset.mem_Icc.mpr ⟨Nat.zero_le _, hw6le⟩⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
        exact ⟨hc.1, rfl, rfl, rfl⟩
    · intro hy
      rcases Finset.mem_biUnion.mp hy with ⟨w, hw, hyw⟩
      have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
      have hcond : Y5WeightCondC3zero C w.1 w.2.1 w.2.2 := (Finset.mem_filter.mp hw).2
      have hywf := (Finset.mem_filter.mp hyw).2
      have hyt : y t = true := hywf.1
      have hw1 : w_i C 1 y = w.1 := hywf.2.1
      have hw5 : w_i C 5 y = w.2.1 := hywf.2.2.1
      have hw6 : w_i C 6 y = w.2.2 := hywf.2.2.2
      have hcond' : Y5WeightCondC3zero C (w_i C 1 y) (w_i C 5 y) (w_i C 6 y) := by
        simpa [← hw1, ← hw5, ← hw6] using hcond
      have hy5 : Y5 C t y :=
        (Y5_iff_weights_c3zero C t y htypes hcol h3).2 ⟨hyt, hcond'⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy5⟩
  rw [hA, hB]
  have hdisj : ((W : Set (ℕ × ℕ × ℕ))).PairwiseDisjoint F := by
    intro a ha b hb hab
    change Disjoint (F a) (F b)
    rw [Finset.disjoint_left]
    intro y hya hyb
    have ha' := (Finset.mem_filter.mp hya).2
    have hb' := (Finset.mem_filter.mp hyb).2
    have h1 : a.1 = b.1 := ha'.2.1.symm.trans hb'.2.1
    have h5 : a.2.1 = b.2.1 := ha'.2.2.1.symm.trans hb'.2.2.1
    have h6 : a.2.2 = b.2.2 := ha'.2.2.2.symm.trans hb'.2.2.2
    exact hab (Prod.ext h1 (Prod.ext h5 h6))
  rw [Finset.card_biUnion hdisj]
  simp [W, S, F, Finset.sum_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro w1 hw1
  apply Finset.sum_congr rfl
  intro w5 hw5
  apply Finset.sum_congr rfl
  intro w6 hw6
  by_cases hcond : Y5WeightCondC3zero C w1 w5 w6
  · rw [if_pos hcond, if_pos hcond]
    have hw1pos : 1 ≤ w1 := (Finset.mem_Icc.mp hw1).1
    exact count_words_htrue_weights_1356 C htypes h3 t hcol w1 w5 w6 hw1pos
  · rw [if_neg hcond, if_neg hcond]
end N4Code
