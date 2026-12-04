-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.completedLFunction_eq_rootNumber_mul_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:40:04.774662+00:00
-- url     : https://prove2.me/submissions/770dda8f-487e-4a97-8677-dbc23e8bfeb8

import Mathlib
import Definitions.hex_13.hex_87.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremTrivial
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Theorems.hex_b3.hex_07.Thm_GroundTheory_Global_HeckeCharacter_discrNormConductor_inv
import Theorems.hex_63.hex_1f.Thm_GroundTheory_Global_HeckeCharacter_discrNormConductor_pos
import Theorems.hex_f1.hex_5c.Thm_GroundTheory_Global_HeckeCharacter_testFunction_mem
import Theorems.hex_84.hex_9f.Thm_GroundTheory_Global_tateZeta_eq_tateZeta_one_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution {s : ℂ}
    (h : tateZeta (adelicFourier K χ.testFunction) χ⁻¹ (1 - s) =
      χ.fourierConst χ.conductorDifferentIdele *
        (χ.toIdele (ofFinite χ.conductorDifferentIdele) : ℂ) *
        (χ.discrNormConductor : ℂ) ^ (1 - s) * tateZeta (χ⁻¹).testFunction χ⁻¹ (1 - s)) :
    χ.completedLFunction s = χ.rootNumber * χ⁻¹.completedLFunction (1 - s) := by
  have hA : (χ.discrNormConductor : ℂ) ≠ 0 := ofReal_ne_zero.2 χ.discrNormConductor_pos.ne'
  rw [completedLFunction, tateZeta_eq_tateZeta_one_sub χ.testFunction_mem, h, rootNumber,
    completedLFunction, discrNormConductor_inv]
  have hc : (χ.discrNormConductor : ℂ) ^ (s / 2) * (χ.discrNormConductor : ℂ) ^ (1 - s) =
      (χ.discrNormConductor : ℂ) ^ (1 / 2 : ℂ) * (χ.discrNormConductor : ℂ) ^ ((1 - s) / 2) := by
    rw [← cpow_add _ _ hA, ← cpow_add _ _ hA]
    congr 1
    ring
  linear_combination (((π : ℂ) ^ nrComplexPlaces K)⁻¹ * χ.fourierConst χ.conductorDifferentIdele *
    (χ.toIdele (ofFinite χ.conductorDifferentIdele) : ℂ) * tateZeta (χ⁻¹).testFunction χ⁻¹ (1 - s)) * hc
end GroundTheory.Global.HeckeCharacter
