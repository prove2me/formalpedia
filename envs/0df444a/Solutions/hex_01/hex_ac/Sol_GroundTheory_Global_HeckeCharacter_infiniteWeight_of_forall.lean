-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.infiniteWeight_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:25:37.841389+00:00
-- url     : https://prove2.me/submissions/238f7b11-4cd9-4d76-99ba-a701a524aee7

import Mathlib
import Definitions.hex_10.hex_11.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremConj
import Definitions.hex_13.hex_87.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremTrivial
import Theorems.hex_b5.hex_cf.Thm_GroundTheory_Global_HeckeCharacter_infiniteParams_of_forall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable {χ : HeckeCharacter K} {τ : ℝ}
  (hτ : ∀ x : IdeleGroup K, (χ.toIdele x : ℂ) = ((ideleModule K x : ℝ) : ℂ) ^ ((τ : ℂ) * I))
include hτ
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution (w : InfinitePlace K) : χ.infiniteWeight w = 0 := by
  rw [infiniteWeight, infiniteParams_of_forall hτ]
end GroundTheory.Global.HeckeCharacter
