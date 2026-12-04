-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.rootNumber_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:22:10.066982+00:00
-- url     : https://prove2.me/submissions/da3d4e83-5222-4f5d-b5ac-f344395ae772

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_a8.hex_26.Def_GroundTheory_GlobalFields_TateThesis_DedekindContinuation
import Theorems.hex_e5.hex_78.Thm_GroundTheory_Global_rootNumber_mul_volume
import Theorems.hex_72.hex_12.Thm_GroundTheory_Global_HeckeCharacter_rootNumber_mul_rootNumber_inv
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
open scoped NumberField.AdeleRing Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open HeckeCharacter
variable (K)
namespace GroundTheory.Global
namespace HeckeCharacter
theorem _root_.solution : (1 : HeckeCharacter K).rootNumber = 1 := by
  have h2 := (1 : HeckeCharacter K).rootNumber_mul_rootNumber_inv
  rw [inv_one] at h2
  have h := rootNumber_mul_volume K
  have ha : 0 < |(discr K : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K))
  have hv : 0 < (normOneClassMeasure K univ).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (normOneClassMeasure_univ_toReal_ne_zero K).symm
  have hb : 0 < |(discr K : ℝ)| ^ (-(1 / 2 : ℝ)) * (normOneClassMeasure K univ).toReal :=
    mul_pos (Real.rpow_pos_of_pos ha _) hv
  have hW : (1 : HeckeCharacter K).rootNumber = ((dedekindZeta_residue K /
      (|(discr K : ℝ)| ^ (-(1 / 2 : ℝ)) * (normOneClassMeasure K univ).toReal) : ℝ) : ℂ) := by
    rw [ofReal_div, ← h, mul_div_cancel_right₀ _ (ofReal_ne_zero.2 hb.ne')]
  have ht : 0 < dedekindZeta_residue K /
      (|(discr K : ℝ)| ^ (-(1 / 2 : ℝ)) * (normOneClassMeasure K univ).toReal) :=
    div_pos (dedekindZeta_residue_pos K) hb
  rw [hW, ← ofReal_mul, ofReal_eq_one] at h2
  rw [hW, show dedekindZeta_residue K /
      (|(discr K : ℝ)| ^ (-(1 / 2 : ℝ)) * (normOneClassMeasure K univ).toReal) = 1 by nlinarith,
    ofReal_one]
end HeckeCharacter
end GroundTheory.Global
