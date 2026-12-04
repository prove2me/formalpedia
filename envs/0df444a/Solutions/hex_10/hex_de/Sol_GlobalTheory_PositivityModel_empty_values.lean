-- Prove2me | solution 1 for GlobalTheory.PositivityModel.empty_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:34:12.734495+00:00
-- url     : https://prove2.me/submissions/ca97d0c2-fd68-443a-b690-a27d8a63f1c5

import Mathlib
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_47.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotHasNonzeroSecOfIsEmpty
import Theorems.hex_e5.hex_63.Thm_GlobalTheory_PositivityModel_not_hasNonzeroSec_of_isEmpty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory GlobalTheory.PositivityModel
variable {k : Type} [Field k] {X : Scheme.{0}} [Algebra k Γ(X, ⊤)] {H L N A : LB X}
namespace GlobalTheory.PositivityModel
theorem _root_.solution [IsEmpty X] : ¬ IsBig k L ∧ ¬ IsPsEff L := by
  refine ⟨fun h => not_hasNonzeroSec_of_isEmpty h.frequently_hasNonzeroSec.exists.choose_spec,
    fun h => ?_⟩
  obtain ⟨_, -, hs⟩ := h.2
  obtain ⟨_, -, hr⟩ := hs 1 le_rfl
  exact not_hasNonzeroSec_of_isEmpty hr
end GlobalTheory.PositivityModel
