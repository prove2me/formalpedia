-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.LFunction_eq_mul_completedLFunction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:12:06.276385+00:00
-- url     : https://prove2.me/submissions/e8a99b4d-ebb9-4535-afc5-28f7ff84a390

import Mathlib
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Theorems.hex_16.hex_c4.Thm_GroundTheory_Global_HeckeCharacter_completedLFunction_eq
import Theorems.hex_52.hex_79.Thm_GroundTheory_Global_HeckeCharacter_discrNormConductor_cpow_ne_zero
import Theorems.hex_46.hex_b8.Thm_GroundTheory_Global_HeckeCharacter_gammaFactor_ne_zero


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
theorem _root_.solution {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s = (χ.discrNormConductor : ℂ) ^ (-(s / 2)) * (χ.gammaFactor s)⁻¹ *
      χ.completedLFunction s := by
  have h1 := χ.discrNormConductor_cpow_ne_zero (s / 2)
  have h2 := χ.gammaFactor_ne_zero (by linarith : 0 < s.re)
  rw [χ.completedLFunction_eq hs, cpow_neg]
  field_simp
end GroundTheory.Global.HeckeCharacter
