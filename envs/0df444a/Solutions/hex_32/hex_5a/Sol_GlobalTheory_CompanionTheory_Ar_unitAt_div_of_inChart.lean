-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.unitAt_div_of_inChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:38:30.542825+00:00
-- url     : https://prove2.me/submissions/c7d2c2aa-4f7d-491f-9580-94b19af10c95

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E : Type} [AddCommGroup E] [Module Ω E]
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X} {p : Cpt ξ}
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution {κ : Type} {x : κ → Ω} {c c' : κ} (h : InChart ξ x c p) (h' : InChart ξ x c' p) :
    unitAt ξ p (x c' / x c) :=
  ⟨div_ne_zero h'.1 h.1, h.2 c', by rw [inv_div]; exact h'.2 c⟩
end GlobalTheory.CompanionTheory.Ar
