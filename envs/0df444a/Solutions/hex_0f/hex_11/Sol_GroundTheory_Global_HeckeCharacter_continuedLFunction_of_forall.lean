-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.continuedLFunction_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:00:02.857664+00:00
-- url     : https://prove2.me/submissions/bf0b82f0-6ff2-4e52-bb0a-a1129c3a7cf0

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Theorems.hex_52.hex_ae.Thm_GroundTheory_Global_HeckeCharacter_choose_eq_of_forall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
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
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution :
    χ.continuedLFunction = Function.update χ.normalizedLFunction (-((τ : ℂ) * I))
      (limUnder (𝓝[≠] (-((τ : ℂ) * I))) χ.normalizedLFunction) := by
  have h : ∃ τ : ℝ, ∀ x : IdeleGroup K,
      (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I) := ⟨τ, hτ⟩
  rw [continuedLFunction, dif_pos h, choose_eq_of_forall hτ h]
end GroundTheory.Global.HeckeCharacter
