-- Prove2me | solution 1 for GlobalTheory.T.stableLatticePair_orbits_finite_and_card_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T04:33:29.622463+00:00
-- url     : https://prove2.me/submissions/d44437bd-b4d0-4cee-84d1-0024801a9c40

import Mathlib
import Definitions.hex_20.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableLatticePairOrbitsFiniteAndCardProd
import Definitions.hex_c2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComapInlMemStLat
import Definitions.hex_69.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableLatticePairOrbitsFiniteAndCardProdStatement
import Theorems.hex_1c.hex_78.Thm_GlobalTheory_UnitLemma_latPair_orbit_finite_and_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O E A₁ A₂ : Type) [CommRing O] [Field E] [CommRing A₁] [CommRing A₂] [Algebra O A₁] [Algebra O A₂] [Algebra E A₁] [Algebra E A₂] (g₁ : A₁) (g₂ : A₂), Finite (MulAction.orbitRel.Quotient A₁ˣ (stLat O E g₁)) → Finite (MulAction.orbitRel.Quotient A₂ˣ (stLat O E g₂)) → Finite (MulAction.orbitRel.Quotient (A₁ × A₂)ˣ (LatPair O E g₁ g₂)) ∧ ∀ (f₁ : stLat O E g₁ → ℚ) (f₂ : stLat O E g₂ → ℚ), (∀ (t : A₁ˣ) (y : stLat O E g₁), f₁ (t • y) = f₁ y) → (∀ (t : A₂ˣ) (y : stLat O E g₂), f₂ (t • y) = f₂ y) → ∑ᶠ o : MulAction.orbitRel.Quotient (A₁ × A₂)ˣ (LatPair O E g₁ g₂), f₁ (Quotient.out o).1 * f₂ (Quotient.out o).2 = (∑ᶠ o : MulAction.orbitRel.Quotient A₁ˣ (stLat O E g₁), f₁ (Quotient.out o)) * (∑ᶠ o : MulAction.orbitRel.Quotient A₂ˣ (stLat O E g₂), f₂ (Quotient.out o)) := by
  first | exact @GlobalTheory.UnitLemma.latPair_orbit_finite_and_sum | exact GlobalTheory.UnitLemma.latPair_orbit_finite_and_sum | (intros; apply GlobalTheory.UnitLemma.latPair_orbit_finite_and_sum <;> assumption)
end _root_.GlobalTheory.T
