-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter.hostChar_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:44:24.399608+00:00
-- url     : https://prove2.me/submissions/22aad5e9-aa22-4bbd-8458-8a0c3ac84230

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_9e.hex_e7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DegreeIdentityCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter
theorem _root_.solution (H : Host E) : hostChar H ≠ 1 := by
  haveI : Fact H.d.Prime := ⟨H.d_prime⟩
  have h2 : ringChar (ZMod H.d) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    have := H.d_mod
    omega
  exact (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).2 (quadraticChar_ne_one h2)
end GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter
