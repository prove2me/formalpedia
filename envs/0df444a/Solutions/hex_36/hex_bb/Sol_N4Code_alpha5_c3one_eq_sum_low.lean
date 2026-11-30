-- Prove2me | solution 1 for N4Code.alpha5_c3one_eq_sum_low
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:04:41.682044+00:00
-- url     : https://prove2.me/submissions/ac7b5f11-7829-423d-99be-0790999f4ee6

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_bd.hex_9d.Thm_N4Code_Y5_iff_weights_c3one
import Theorems.hex_32.hex_d6.Thm_N4Code_Y5_dist_c3one
import Theorems.hex_02.hex_23.Thm_N4Code_alpha5_c3one_eq_sum_aux
import Theorems.hex_3c.hex_4f.Thm_N4Code_Y5WeightCond_c3one_low_iff

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6)
    (hcol : C t = col1) (h3 : count C 3 = 1)
    (hpar36 : Even (count C 3) ↔ Even (count C 6))
    (hpar53 : Even (count C 5) ↔ Even (count C 3))
    (htotal : totalCounts C {1, 3, 5, 6} = n) :
    alpha5 C t (n / 2) =
      ∑ w1 ∈ Finset.Icc 1 (count C 1),
        ∑ w5 ∈ Finset.Icc 0 (count C 5),
          ∑ w6 ∈ Finset.Icc 0 (count C 6),
            if Y5LowCondC3one C w1 w5 w6 then
              Nat.choose (count C 1 - 1) (w1 - 1) * Nat.choose (count C 5) w5 *
                Nat.choose (count C 6) w6
            else 0 := by
  have hdist : ∀ y : Word n, Y5 C t y → (dCode C y = n / 2 ↔ w_i C 3 y = 0) := by
    intro y hy
    have hd := (Y5_dist_c3one C t y htypes hcol h3 hpar36 hpar53 htotal hy).1
    constructor
    · intro h
      omega
    · intro h
      omega
  have hcond : ∀ y : Word n, Y5 C t y → w_i C 3 y = 0 →
      Y5WeightCondC3one C 0 (w_i C 1 y) (w_i C 5 y) (w_i C 6 y) := by
    intro y hy hw3
    have hc := (Y5_iff_weights_c3one C t y htypes hcol h3 hpar36 hpar53).1 hy
    simpa [hw3] using hc.2
  have hcond' : ∀ y : Word n, y t = true → w_i C 3 y = 0 →
      Y5WeightCondC3one C 0 (w_i C 1 y) (w_i C 5 y) (w_i C 6 y) → Y5 C t y := by
    intro y hyt hw3 hc
    exact (Y5_iff_weights_c3one C t y htypes hcol h3 hpar36 hpar53).2 ⟨hyt, by simpa [hw3] using hc⟩
  rw [alpha5_c3one_eq_sum_aux C t (n / 2) 0 htypes hcol h3 hpar36 hpar53 htotal hdist hcond hcond']
  apply Finset.sum_congr rfl
  intro w1 hw1
  apply Finset.sum_congr rfl
  intro w5 hw5
  apply Finset.sum_congr rfl
  intro w6 hw6
  by_cases hc : Y5LowCondC3one C w1 w5 w6
  · rw [if_pos hc, if_pos ((Y5WeightCond_c3one_low_iff C w1 w5 w6).2 hc)]
  · rw [if_neg hc, if_neg]
    intro h
    exact hc ((Y5WeightCond_c3one_low_iff C w1 w5 w6).1 h)
end N4Code
