-- Prove2me | solution 1 for GlobalTheory.Harm.isWeightedHomogeneous_rename_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:43:16.310426+00:00
-- url     : https://prove2.me/submissions/a91e5122-ae0f-4f88-bb32-2b0fcb79d51e

import Mathlib
import Definitions.hex_5b.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_FlagBasis
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConjEmbRt
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoordLetterEquivApplyConjugate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open GlobalTheory GlobalTheory.Harm
namespace GlobalTheory.Harm
theorem _root_.solution {R σ τ M : Type*} [CommSemiring R] [AddCommMonoid M]
    {f : σ → τ} (hf : Function.Injective f) (w : τ → M) (P : MvPolynomial σ R) (d : M) :
    IsWeightedHomogeneous w (rename f P) d ↔ IsWeightedHomogeneous (w ∘ f) P d := by
  classical
  have hw (m : σ →₀ ℕ) : Finsupp.weight w (m.mapDomain f) = Finsupp.weight (w ∘ f) m := by
    simp only [Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
    rfl
  constructor
  · intro h m hm
    rw [← hw]
    exact h (by rwa [coeff_rename_mapDomain f hf])
  · intro h m hm
    obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero f P m hm
    rw [hw, h hu]
end GlobalTheory.Harm
