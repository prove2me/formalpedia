-- Prove2me | solution 1 for GlobalTheory.FJCheck.SSgt_eq_SS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:33:46.395585+00:00
-- url     : https://prove2.me/submissions/9e5b008f-7bdc-4ce7-bb80-1dd532c8e0cb

import Mathlib
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_ad.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodLatticeCountable
import Definitions.hex_d8.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_M3bExpHolds
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_a2.hex_42.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_MemSSgtOfZeroOnDom
import Theorems.hex_c5.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_FD_BoundedSectionAlgebra_sign_of_bdd
import Theorems.hex_3e.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_FD_moderateCoefficientPositivity_holds
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FJCheck
open ReciprocityTheory.ChartRestriction.G.FD NumberField MeasureTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace GlobalTheory.FJCheck
theorem _root_.solution (la : Wt X.Ψ r) {c : ℝ} (hc : c ≤ 0) : X.SSgt la c = X.SS la := by
  ext P
  refine ⟨fun h => h.1, fun hP => ⟨hP, fun ξ hξ ν hν x hx => ?_⟩⟩
  by_contra h
  have hs := BoundedSectionAlgebra.sign_of_bdd X moderateCoefficientPositivity_holds hP.1 hξ ν hx h
  have hsum : ∑ τ, ν τ = 0 := le_antisymm (hν.trans hc) (Finset.sum_nonneg fun τ _ => hs τ)
  have h0 : ν = 0 := funext fun τ =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun τ _ => hs τ)).1 hsum τ (Finset.mem_univ _)
  subst h0
  exact h (hP.2 ξ hξ x hx)
end GlobalTheory.FJCheck
