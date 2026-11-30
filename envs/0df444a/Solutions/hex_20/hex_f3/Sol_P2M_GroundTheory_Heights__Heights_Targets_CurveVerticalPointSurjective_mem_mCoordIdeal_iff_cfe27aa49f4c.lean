-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointSurjective_mem_mCoordIdeal_iff_cfe27aa49f4c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:19:55.901066+00:00
-- url     : https://prove2.me/submissions/9612bd98-1e7c-4636-be5e-8d5ea3377aff

import Mathlib
import Definitions.hex_8b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertPointLengthSteps
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_30.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_MemMCoordIdealIff
import Theorems.hex_21.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_mConeMap_homog_81b55e75614a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo HilbertSamuel.SectionBounded
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointSurjective
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointSurjective
theorem _root_.solution {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) {g : MRing ι} {d : K → ℕ}
    (hg : IsMultiHomog g d) : g ∈ mCoordIdeal y ↔ aeval y g = 0 := by
  rw [mCoordIdeal, RingHom.mem_ker, mConeMap_homog y hg, mul_eq_zero, C_eq_zero]
  exact or_iff_left (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (X_ne_zero k))
end GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointSurjective
