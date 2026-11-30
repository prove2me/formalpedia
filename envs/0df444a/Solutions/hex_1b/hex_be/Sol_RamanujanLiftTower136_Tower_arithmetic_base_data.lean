-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.arithmetic_base_data
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:32:13.265648+00:00
-- url     : https://prove2.me/submissions/7d6b8b18-5fc0-4112-9326-8b3f849d7e9d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_bc.hex_b7.Thm_RamanujanLiftTower136_Tower_narrow_class_number_one
import Theorems.hex_c5.hex_7a.Thm_RamanujanLiftTower136_Tower_eichler_scalar_units
import Theorems.hex_75.hex_3b.Thm_RamanujanLiftTower136_Tower_level_class_count
import Theorems.hex_7d.hex_7b.Thm_RamanujanLiftTower136_Tower_level_zero_units

open RamanujanLiftTower136.Tower in
theorem solution :
  narrowClassOne ∧
  (∀ (A : Set D) (m : ℕ), 2 ≤ m → eichlerLevel A m →
    onlyScalarUnits A ∧ ∀ I, locallyPrincipal A I → onlyScalarUnits (leftOrder I)) ∧
  (∀ n : ℕ, Nat.card (ClassSet (levelOrder n)) = 2^n) ∧
  onlyScalarUnits (levelOrder 0) :=
  ⟨narrow_class_number_one, fun A m hm hA => eichler_scalar_units A m hm hA, level_class_count,
    level_zero_units⟩
