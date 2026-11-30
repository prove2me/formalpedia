-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_prod_X_natAdd_09b1d7ed38b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:19:36.728045+00:00
-- url     : https://prove2.me/submissions/5bdb9a8a-bd1a-4f16-b14d-0b757382f526

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
variable {F : Type*} [Field F] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  (I : IFamily F ι) (V : Ideal (MRingOver F ι)) (e : ℕ)
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
theorem _root_.solution (N n : ℕ) :
    (∏ j : Fin n, X (Fin.natAdd N j) : MvPolynomial (Fin (N + n)) ℤ) =
      rename (Fin.natAdd N) (monomial (∑ j : Fin n, Finsupp.single j 1) 1) := by
  rw [monomial_sum_one, map_prod]
  simp [rename_X, ← X.eq_1]
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
