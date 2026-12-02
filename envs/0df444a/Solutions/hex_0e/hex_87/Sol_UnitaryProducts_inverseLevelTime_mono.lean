-- Prove2me | solution 1 for UnitaryProducts.inverseLevelTime_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:12:40.916059+00:00
-- url     : https://prove2.me/submissions/29fb6e94-38d7-479d-9857-d9927a3a6e1a

module
public import Definitions.hex_ea.hex_6b.Def_UnitaryProducts_Approximation_SimulationError
public import Definitions.hex_6a.hex_9c.Def_UnitaryProducts_Evolution_ExplicitSchedule
public import Theorems.hex_50.hex_20.Thm_UnitaryProducts_level_nonempty
public import Theorems.hex_09.hex_af.Thm_UnitaryProducts_level_bdd
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_9a.hex_72.Thm_UnitaryProducts_inverseLevelTime_mem
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.inverseLevelTime_last

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set MeasureTheory
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {φ : ℝ → ℝ} {T : ℝ} {n : ℕ}
    (hT : 0 ≤ T) (hℓ : 0 ≤ φ T - φ 0) :
    Monotone (inverseLevelTime φ T n) := by
  intro i j hij
  by_cases hi : i = 0
  · subst i
    simpa using (inverseLevelTime_mem hT hℓ j).1
  by_cases hj : n ≤ j
  · simpa [inverseLevelTime, show j ≠ 0 by omega, hj] using
      (inverseLevelTime_mem hT hℓ i).2
  have hi' : ¬n ≤ i := by omega
  rw [inverseLevelTime, if_neg hi, if_neg hi', inverseLevelTime,
    if_neg (show j ≠ 0 by omega), if_neg hj]
  exact csInf_le_csInf (level_bdd φ T n i) (level_nonempty hT hℓ (by omega)) fun x hx ↦
    ⟨hx.1, (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hij) hℓ)
      (Nat.cast_nonneg n)).trans hx.2⟩
end UnitaryProducts
