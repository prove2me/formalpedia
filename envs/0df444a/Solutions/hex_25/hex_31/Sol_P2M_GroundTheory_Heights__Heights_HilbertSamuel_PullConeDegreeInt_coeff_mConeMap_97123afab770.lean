-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_coeff_mConeMap_97123afab770
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:28:45.378131+00:00
-- url     : https://prove2.me/submissions/ba18b0a9-5495-4647-9915-d2036f94c79f

import Mathlib
import Definitions.hex_f3.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeDegreeInt
import Definitions.hex_7a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegree
import Definitions.hex_fc.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegreeInt
import Theorems.hex_00.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_mConeMap_eq_c4221e41c55b
import Theorems.hex_df.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_prod_X_pow_eq_monomial_13903ffb879f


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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial BlockImageHilb
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeDegreeInt
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeDegreeInt
theorem _root_.solution (y : (Σ k, ι k) → Ω) (f : MRing ι) (n : K → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm n) (mConeMap y f) =
      aeval y (weightedHomogeneousComponent (NumbersDVR.blockWeight ι) n f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial m r =>
    have hm := isWeightedHomogeneous_monomial (NumbersDVR.blockWeight ι) m r rfl
    rw [mConeMap_eq y hm, PullConeDegree.prod_X_pow_eq_monomial, C_mul_monomial, mul_one, coeff_monomial,
      weightedHomogeneousComponent_of_mem (n := Finsupp.weight (NumbersDVR.blockWeight ι) m) hm]
    by_cases h : n = Finsupp.weight (NumbersDVR.blockWeight ι) m
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (fun h' => h (Finsupp.equivFunOnFinite.symm.injective h').symm), map_zero]
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, map_add, map_add]
end GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeDegreeInt
