-- Prove2me | solution 1 for GroundTheory.LocalField.setIntegral_ordShell_eq_haarIntegers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:58:40.94041+00:00
-- url     : https://prove2.me/submissions/b2c663f7-75d0-4995-a101-7c89fc9cbc55

import Mathlib
import Definitions.hex_da.hex_a3.Def_GroundTheory_LocalFields_LocalZetaTate
import Definitions.hex_39.hex_1d.Def_GroundTheory_LocalFields_PadicLogHom
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_81.hex_30.Thm_GroundTheory_LocalField_integral_multHaar_mul_modulus
import Theorems.hex_44.hex_82.Thm_GroundTheory_LocalField_measurableSet_ordShell
import Theorems.hex_bf.hex_40.Thm_GroundTheory_LocalField_measurableSet_valBall
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_12.hex_e8.Thm_GroundTheory_LocalField_modulus_of_ne_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_7d.hex_b2.Thm_GroundTheory_LocalField_residueCard_ne_zero_complex
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable [MeasurableSpace K] [BorelSpace K]
namespace GroundTheory.LocalField
theorem _root_.solution (F : K → ℂ) (m : ℤ) :
    ∫ u in ordShell K m, F u ∂multHaar K =
      (((multHaarConst K).toReal * (residueCard K : ℝ) ^ m : ℝ) : ℂ) *
        ∫ x in (valBall K m : Set K) \ valBall K (m + 1), F x ∂haarIntegers K := by
  set S : Set K := (valBall K m : Set K) \ valBall K (m + 1) with hSdef
  have hS : MeasurableSet S := (measurableSet_valBall m).diff (measurableSet_valBall (m + 1))
  have hmem : ∀ u : Kˣ, u ∈ ordShell K m ↔ (u : K) ∈ S := fun u => by
    simp only [S, mem_ordShell, Set.mem_sdiff, SetLike.mem_coe, mem_valBall_iff_le_ord u.ne_zero]
    omega
  have hq : (residueCard K : ℂ) ≠ 0 := residueCard_ne_zero_complex
  let h : K → ℂ := S.indicator fun x => F x * (residueCard K : ℂ) ^ m
  have hpt : ∀ u : Kˣ, (ordShell K m).indicator (fun u : Kˣ => F u) u =
      h u * ((modulus (u : K) : ℝ) : ℂ) := by
    intro u
    simp only [h]
    by_cases hu : u ∈ ordShell K m
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem ((hmem u).mp hu),
        modulus_of_ne_zero u.ne_zero, mem_ordShell.mp hu]
      push_cast
      rw [mul_assoc, ← zpow_add₀ hq, add_neg_cancel, zpow_zero, mul_one]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt (hmem u).mpr hu), zero_mul]
  rw [← integral_indicator (measurableSet_ordShell m)]
  rw [show (fun u : Kˣ => (ordShell K m).indicator (fun u : Kˣ => F u) u) =
    fun u : Kˣ => h u * ((modulus (u : K) : ℝ) : ℂ) from funext hpt]
  rw [integral_multHaar_mul_modulus h, integral_indicator hS, integral_mul_const]
  push_cast
  ring
end GroundTheory.LocalField
