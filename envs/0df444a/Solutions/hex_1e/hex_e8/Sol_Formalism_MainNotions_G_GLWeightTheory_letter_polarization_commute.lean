-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.letter_polarization_commute
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:34:06.719237+00:00
-- url     : https://prove2.me/submissions/981dafe2-0f04-4ff7-b168-b3298540b5ae

import Definitions.hex_4a.hex_c8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolarizationDividedPowerMonomial
import Definitions.hex_2b.hex_e3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PolynomialMemWeightSpaceIff
import Definitions.hex_dc.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IntegralGeneratorsPreserveLattice
import Theorems.hex_0b.hex_44.Thm_Formalism_MainNotions_G_GLWeightTheory_polarization_commute


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
variable {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (LL : Letters ι) (S : Set ι) (a b : Fin n) (l l' : ι) (h : l ≠ l') :
    Commute (letterPolarization K LL S a b l) (letterPolarization K LL S a b l') := by
  have hne : ∀ x y : Fin n, ((l, x) : ι × Fin n) ≠ (l', y) := fun x y hxy => h (congrArg Prod.fst hxy)
  have hc : ∀ x y x' y' : Fin n, Commute (polarizationOperator K (l, x) (l, y)) (polarizationOperator K (l', x') (l', y')) :=
    fun x y x' y' => polarization_commute _ _ _ _ (hne _ _) (hne _ _) (hne _ _).symm
  unfold letterPolarization
  by_cases h1 : l ∈ S
  · by_cases h2 : l' ∈ S
    · rw [if_pos h1, if_pos h2]
      by_cases v1 : LL.vec l = true <;> by_cases v2 : LL.vec l' = true
      · rw [if_pos v1, if_pos v2]
        exact hc _ _ _ _
      · rw [if_pos v1, if_neg v2]
        exact (hc _ _ _ _).neg_right
      · rw [if_neg v1, if_pos v2]
        exact (hc _ _ _ _).neg_left
      · rw [if_neg v1, if_neg v2]
        exact (hc _ _ _ _).neg_left.neg_right
    · rw [if_neg h2]
      exact Commute.zero_right _
  · rw [if_neg h1]
    exact Commute.zero_left _
end Formalism.MainNotions.G.GLWeightTheory
