-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatModel.dual_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:56:20.611281+00:00
-- url     : https://prove2.me/submissions/696279a5-f652-44f5-a283-e9a73b500c90

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.LatModel
theorem _root_.solution : Lat.dual (ξ := ξZ) (E := ℚ) (fun _ => ⊥) = fun _ => ⊤ := by
  funext p
  refine eq_top_iff.2 fun w _ e he => ?_
  rw [(Submodule.mem_bot _).1 he, map_zero]; exact zero_mem _
end GlobalTheory.CompanionTheory.Ar.LatModel
