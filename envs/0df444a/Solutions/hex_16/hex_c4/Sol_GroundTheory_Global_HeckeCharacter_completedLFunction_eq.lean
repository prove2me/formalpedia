-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.completedLFunction_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T05:28:45.453169+00:00
-- url     : https://prove2.me/submissions/2081b4c1-854c-4126-a34a-9d925558f8f6

import Mathlib
import Definitions.hex_13.hex_87.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremTrivial
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Theorems.hex_cc.hex_2c.Thm_GroundTheory_Global_HeckeCharacter_globalZeta_testFunction
import Theorems.hex_bb.hex_14.Thm_GroundTheory_Global_HeckeCharacter_pi_pow_nrComplexPlaces_ne_zero
import Theorems.hex_f1.hex_5c.Thm_GroundTheory_Global_HeckeCharacter_testFunction_mem
import Theorems.hex_c3.hex_f6.Thm_GroundTheory_Global_tateZeta_eq_globalZeta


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
    χ.completedLFunction s =
      (χ.discrNormConductor : ℂ) ^ (s / 2) * χ.gammaFactor s * χ.LFunction s := by
  rw [completedLFunction, tateZeta_eq_globalZeta χ.testFunction_mem χ hs,
    χ.globalZeta_testFunction hs]
  have hπ := pi_pow_nrComplexPlaces_ne_zero (K := K)
  field_simp
end GroundTheory.Global.HeckeCharacter
