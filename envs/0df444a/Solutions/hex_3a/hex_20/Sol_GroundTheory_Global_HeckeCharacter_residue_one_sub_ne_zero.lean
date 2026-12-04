-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.residue_one_sub_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:07:38.045077+00:00
-- url     : https://prove2.me/submissions/e446842a-587b-400e-a21a-45774a6a50bd

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Theorems.hex_52.hex_79.Thm_GroundTheory_Global_HeckeCharacter_discrNormConductor_cpow_ne_zero
import Theorems.hex_be.hex_3e.Thm_GroundTheory_Global_HeckeCharacter_fourierConst_ne_zero
import Theorems.hex_bb.hex_14.Thm_GroundTheory_Global_HeckeCharacter_pi_pow_nrComplexPlaces_ne_zero
import Theorems.hex_d1.hex_1b.Thm_GroundTheory_Global_HeckeCharacter_toFractionalIdeal_conductorDifferentIdele
import Theorems.hex_c4.hex_70.Thm_GroundTheory_Global_normOneClassMeasure_univ_toReal_ne_zero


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
variable {χ} {τ : ℝ}
  (hτ : ∀ x : IdeleGroup K, (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I))
include hτ
omit hτ
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution :
    ((normOneClassMeasure K univ).toReal : ℂ) * ((π : ℂ) ^ nrComplexPlaces K)⁻¹ *
      (χ.discrNormConductor : ℂ) ^ ((1 - (τ : ℂ) * I) / 2) *
        χ.fourierConst χ.conductorDifferentIdele ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero
    (ofReal_ne_zero.2 (normOneClassMeasure_univ_toReal_ne_zero K))
    (inv_ne_zero pi_pow_nrComplexPlaces_ne_zero)) (χ.discrNormConductor_cpow_ne_zero _))
    (χ.fourierConst_ne_zero χ.toFractionalIdeal_conductorDifferentIdele)
end GroundTheory.Global.HeckeCharacter
