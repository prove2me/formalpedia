-- Prove2me | solution 2 for GlobalTheory.WedgeDiag.lowerWedge_sub_flip
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T09:23:22.719459+00:00
-- url     : https://prove2.me/submissions/46b25819-03f9-4248-a40a-9b709bbac938

import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_83.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorPowerTwoDiagonalAdditiveEqZeroProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WedgeDiag
variable {R : Type} [CommRing R] {I : Type} [LinearOrder I]
theorem solution :
    GlobalTheory.WedgeDiag.lowerWedge (R := R) (I := I) - GlobalTheory.WedgeDiag.lowerWedge.flip = GlobalTheory.WedgeDiag.wedgeBil (M := I →₀ R) := by
  apply Finsupp.lhom_ext'
  intro i
  apply LinearMap.ext_ring
  apply Finsupp.lhom_ext'
  intro j
  apply LinearMap.ext_ring
  have hs : ∀ a b : I →₀ R, exteriorPower.ιMulti R 2 ![b, a] = - exteriorPower.ιMulti R 2 ![a, b] := by
    intro a b
    have h := (exteriorPower.ιMulti R 2).map_swap ![a, b] (i := 0) (j := 1) (by decide)
    have e : ![a, b] ∘ Equiv.swap 0 1 = ![b, a] := by
      ext k; fin_cases k <;> rfl
    simpa [e] using h
  simp [GlobalTheory.WedgeDiag.lowerWedge, GlobalTheory.WedgeDiag.wedgeBil]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.not_gt]
  · subst h
    have := (exteriorPower.ιMulti R 2).map_eq_zero_of_eq ![Finsupp.single i (1:R), Finsupp.single i 1] (i := 0) (j := 1) (by simp) (by decide)
    simp [this]
  · have h' : ¬ i < j := h.not_gt
    simp only [h', if_false, h, if_true]
    rw [zero_sub, hs]; simp
