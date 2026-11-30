-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_map_linearEquiv_selfDualPi_463f261da6e2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:58:16.161893+00:00
-- url     : https://prove2.me/submissions/cfde9773-dad1-4020-b4b6-96b7a0c8aeff

import Mathlib
import Definitions.hex_23.hex_a3.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarch
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Theorems.hex_ad.hex_c9.Thm_P2M_GroundTheory_Heights__Theta_distribHaarChar_linearEquiv_e542fde8ac05
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.LocalField ValuativeRel MeasureTheory Measure Topology Filter Matrix
open scoped WithZero NNReal ENNReal Pointwise ComplexConjugate
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [MeasurableSpace F] [BorelSpace F] {ψ : AddChar F Circle}
namespace GroundTheory.Heights₂.Theta
theorem _root_.solution (L : (ι → F) ≃ₗ[F] (ι → F)) :
    Measure.map L (selfDualPi ι ψ) =
      ((modulus (LinearEquiv.det L : F))⁻¹ : ℝ≥0) • selfDualPi ι ψ := by
  have hL : Measurable (L : (ι → F) → (ι → F)) :=
    (linearEquivHomeomorph L).continuous.measurable
  ext s hs
  rw [Measure.map_apply hL hs, Measure.smul_apply]
  have hpre : (L : (ι → F) → (ι → F)) ⁻¹' s = L⁻¹ • s := by
    ext x
    simp [Set.mem_smul_set_iff_inv_smul_mem, LinearEquiv.smul_def]
  rw [hpre, ← distribHaarChar_mul, map_inv, distribHaarChar_linearEquiv, ENNReal.smul_def,
    smul_eq_mul]
end GroundTheory.Heights₂.Theta
