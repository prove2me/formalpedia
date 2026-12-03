-- Prove2me | solution 1 for GroundTheory.LocalField.setIntegral_units_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:30:35.732325+00:00
-- url     : https://prove2.me/submissions/39e63bd2-e9c3-4aaa-aa22-003a67aa1557

import Mathlib
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Theorems.hex_58.hex_e8.Thm_GroundTheory_LocalField_unitsModRep_mem
import Theorems.hex_26.hex_77.Thm_GroundTheory_LocalField_mem_unitsModCoset
import Theorems.hex_d3.hex_9e.Thm_GroundTheory_LocalField_mem_unitsModCoset_mk
import Theorems.hex_52.hex_3d.Thm_GroundTheory_LocalField_unitsModCoset_subset
import Theorems.hex_9d.hex_99.Thm_GroundTheory_LocalField_eq_of_mem_unitsModCoset
import Theorems.hex_cb.hex_55.Thm_GroundTheory_LocalField_measurableSet_unitsModCoset
import Theorems.hex_c5.hex_d3.Thm_GroundTheory_LocalField_multHaar_unitsModCoset
import Theorems.hex_1e.hex_ab.Thm_GroundTheory_LocalField_multHaar_unitFiltrationUnits_lt_top
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_da.hex_ea.Thm_GroundTheory_LocalField_isOpen_unitFiltrationUnits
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
theorem _root_.solution {c : ℕ} (G : Kˣ → ℂ)
    (hG : ∀ x ∈ unitFiltrationUnits K 0, ∀ w ∈ unitFiltrationUnits K c, G (x * w) = G x) :
    ∫ u in (unitFiltrationUnits K 0 : Set Kˣ), G u ∂multHaar K =
      ((multHaar K (unitFiltrationUnits K c)).toReal : ℂ) *
        ∑ t : unitsModFiltration K c, G (unitsModRep t) := by
  classical
  have hcover : (unitFiltrationUnits K 0 : Set Kˣ).indicator G =
      fun u => ∑ t : unitsModFiltration K c, (unitsModCoset t).indicator
        (fun _ => G (unitsModRep t)) u := by
    funext u
    by_cases hu : u ∈ (unitFiltrationUnits K 0 : Set Kˣ)
    · set t0 : unitsModFiltration K c := QuotientGroup.mk ⟨u, hu⟩
      have hu0 : u ∈ unitsModCoset t0 := mem_unitsModCoset_mk hu
      rw [Set.indicator_of_mem hu, Finset.sum_eq_single t0, Set.indicator_of_mem hu0]
      · have := hG _ (unitsModRep_mem t0) _ (mem_unitsModCoset.mp hu0)
        rwa [mul_inv_cancel_left] at this
      · intro t _ ht
        exact Set.indicator_of_notMem (fun h => ht (eq_of_mem_unitsModCoset h hu0)) _
      · intro h
        exact absurd (Finset.mem_univ t0) h
    · rw [Set.indicator_of_notMem hu]
      refine (Finset.sum_eq_zero fun t _ => Set.indicator_of_notMem ?_ _).symm
      exact fun h => hu (unitsModCoset_subset t h)
  have hint : ∀ t : unitsModFiltration K c,
      Integrable ((unitsModCoset t).indicator fun _ => G (unitsModRep t)) (multHaar K) := by
    intro t
    refine (integrable_indicator_iff (measurableSet_unitsModCoset t)).mpr (integrableOn_const ?_)
    rw [multHaar_unitsModCoset]
    exact (multHaar_unitFiltrationUnits_lt_top c).ne
  rw [← integral_indicator ((isOpen_unitFiltrationUnits 0).measurableSet), hcover,
    integral_finset_sum _ fun t _ => hint t]
  · simp only [integral_indicator_const _ (measurableSet_unitsModCoset _), measureReal_def,
      multHaar_unitsModCoset, Complex.real_smul]
    rw [Finset.mul_sum]
end GroundTheory.LocalField
