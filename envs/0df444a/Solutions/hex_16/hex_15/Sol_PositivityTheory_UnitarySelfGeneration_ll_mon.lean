-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.ll_mon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:43:44.557986+00:00
-- url     : https://prove2.me/submissions/ba145c25-77f8-4cf4-8813-14727533bc9d

import Mathlib
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_a4.hex_68.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LLineiso
import Theorems.hex_0c.hex_15.Thm_PositivityTheory_UnitarySelfGeneration_ll_one
import Theorems.hex_51.hex_71.Thm_PositivityTheory_UnitarySelfGeneration_ll_mul
import Theorems.hex_59.hex_52.Thm_PositivityTheory_UnitarySelfGeneration_ll_Xpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open PositivityTheory PositivityTheory.UnitarySelfGeneration
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution (c : ∀ k, ι k) (d : K → ℕ) : IsMultiHomog (llMon c d) d := by
  classical
  have key : ∀ s : Finset K, IsMultiHomog (∏ k ∈ s, (X ⟨k, c k⟩ : MRing ι) ^ d k)
      (∑ k ∈ s, Pi.single k (d k)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (ll_one (ι := ι))
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk]
      exact ll_mul (ll_Xpow k (c k) _) ih
  have := key Finset.univ
  rwa [Finset.univ_sum_single] at this
end PositivityTheory.UnitarySelfGeneration
