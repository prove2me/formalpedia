-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.continuousAt_continuedLFunction_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:16:20.977288+00:00
-- url     : https://prove2.me/submissions/afeac2e4-bc69-4d42-8f9b-8679190f7598

import Mathlib
import Definitions.hex_23.hex_7a.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheorem
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_c1.hex_fd.Def_GroundTheory_GlobalFields_AnalyticClassNumber_HeckeContinued
import Theorems.hex_0f.hex_11.Thm_GroundTheory_Global_HeckeCharacter_continuedLFunction_of_forall
import Theorems.hex_21.hex_a9.Thm_GroundTheory_Global_HeckeCharacter_exists_tendsto_normalizedLFunction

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
    ContinuousAt χ.continuedLFunction (-((τ : ℂ) * I)) := by
  obtain ⟨L, hL⟩ := exists_tendsto_normalizedLFunction hτ
  rw [continuedLFunction_of_forall hτ, continuousAt_update_same, hL.limUnder_eq]
  exact hL
end GroundTheory.Global.HeckeCharacter
