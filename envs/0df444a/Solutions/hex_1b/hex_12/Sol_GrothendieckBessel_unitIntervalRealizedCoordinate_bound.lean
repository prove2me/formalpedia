-- Prove2me | solution 1 for GrothendieckBessel.unitIntervalRealizedCoordinate_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:22:20.090657+00:00
-- url     : https://prove2.me/submissions/f6c86f20-0a77-4438-bff9-0448507524cd

import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Mathlib.Probability.Kernel.Representation
import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization
import Theorems.hex_e6.hex_d8.Thm_GrothendieckBessel_unitIntervalRealizedCoordinate_apply
import Theorems.hex_30.hex_54.Thm_GrothendieckBessel_ClosedComplexUnitDisk_norm_coe_le_one
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last



set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal unitInterval
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    {J : Type*} [Countable J]
    (g : I → ClosedComplexUnitDiskProduct J) (j : J) {t : ℝ}
    (ht : t ∈ unitInterval) :
    ‖unitIntervalRealizedCoordinate g j t‖ ≤ 1 := by
  let x : I := ⟨t, by simpa [unitInterval] using ht⟩
  have hx : (x : ℝ) = t := rfl
  rw [← hx, unitIntervalRealizedCoordinate_apply]
  exact ClosedComplexUnitDisk.norm_coe_le_one (g x j)
end GrothendieckBessel
