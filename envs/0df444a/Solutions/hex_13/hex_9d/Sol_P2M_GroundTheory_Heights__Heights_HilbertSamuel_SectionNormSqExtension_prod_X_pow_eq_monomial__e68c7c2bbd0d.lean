-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_prod_X_pow_eq_monomial__e68c7c2bbd0d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T00:32:15.298165+00:00
-- url     : https://prove2.me/submissions/4e380132-d161-464c-ac4d-e5060355f247

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution (δ : K → ℕ) :
    (∏ k, (MvPolynomial.X k : MvPolynomial K Ω) ^ δ k) = monomial (Finsupp.equivFunOnFinite.symm δ) 1 := by
  classical
  rw [← MvPolynomial.prod_X_pow_eq_monomial]
  symm
  rw [Finset.prod_subset (Finset.subset_univ _) fun k _ hk => ?_]
  · rfl
  · have h1 : (Finsupp.equivFunOnFinite.symm δ) k = 0 := Finsupp.notMem_support_iff.mp hk
    rw [h1, pow_zero]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
