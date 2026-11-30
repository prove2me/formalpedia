-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_exponent_injective_8511e379272a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:49:12.175677+00:00
-- url     : https://prove2.me/submissions/c631497b-1b68-4ee2-9917-75e2ce5f7b26

import Mathlib
import Definitions.hex_66.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeronese
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecondVeronese
import Theorems.hex_4d.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Veronese_pair_eq_08125051a48e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory
open scoped ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.Veronese
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.Veronese
theorem _root_.solution (D : ℕ) :
    Function.Injective fun q : Ix (Idx D) =>
      (Finsupp.single q.2.1.1 1 + Finsupp.single q.2.1.2 1 : Fin (D + 1) →₀ ℕ) := by
  intro q q' h
  obtain ⟨u, ⟨⟨i, j⟩, hij⟩⟩ := q
  obtain ⟨u', ⟨⟨k, l⟩, hkl⟩⟩ := q'
  obtain ⟨rfl, rfl⟩ := pair_eq hij hkl h
  cases u
  cases u'
  rfl
end GroundTheory.Heights₂.Heights.HilbertSamuel.Veronese
