-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.separatedPowerMatrix_det_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:02.332131+00:00
-- url     : https://prove2.me/submissions/3016cc6f-8370-4b29-8a6a-9499f7f803a5

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Theorems.hex_b5.hex_94.Thm_ColomboGeneralK2_OddSeparatedPowers_separatedPowerMatrix_eq_shifted_mul
import Theorems.hex_24.hex_36.Thm_ColomboGeneralK2_OddSeparatedPowers_shifted_coordinates_pos
import Theorems.hex_04.hex_04.Thm_ColomboGeneralK2_OddSeparatedPowers_rectangular_det_mul
import Theorems.hex_37.hex_ec.Thm_ColomboGeneralK2_OddSeparatedPowers_shifted_minors_product_pos

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution {m r : Nat} {y z : Fin m → ℝ}
    (hy : StrictMono y) (hz : StrictMono z) (hyz : ∀ i j, y i < z j)
    (hmr : m - 1 ≤ r) : 0 < (separatedPowerMatrix m r y z).det := by
  cases m with
  | zero => simp
  | succ n =>
      let c : ℝ := (y (Fin.last n) + z 0) / 2
      have hyc : ∀ i, y i < c := by
        intro i
        have hiy : y i ≤ y (Fin.last n) := hy.monotone (Fin.le_last i)
        have hgap : y (Fin.last n) < z 0 := hyz (Fin.last n) 0
        dsimp [c]
        linarith
      have hcz : ∀ j, c < z j := by
        intro j
        have hzj : z 0 ≤ z j := hz.monotone (Fin.zero_le j)
        have hgap : y (Fin.last n) < z 0 := hyz (Fin.last n) 0
        dsimp [c]
        linarith
      obtain ⟨hypos, hzpos⟩ := shifted_coordinates_pos hyc hcz
      have hmn : n + 1 ≤ r + 1 := by omega
      rw [separatedPowerMatrix_eq_shifted_mul, rectangular_det_mul]
      apply Finset.sum_pos
      · intro e he
        exact shifted_minors_product_pos hy hz hypos hzpos e
      · exact ⟨Fin.castLEOrderEmb hmn, Finset.mem_univ _⟩
end ColomboGeneralK2.OddSeparatedPowers
