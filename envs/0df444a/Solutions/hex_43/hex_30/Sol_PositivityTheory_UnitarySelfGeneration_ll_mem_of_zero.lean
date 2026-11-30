-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.ll_mem_of_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:40:49.94174+00:00
-- url     : https://prove2.me/submissions/bf659dbb-5414-4918-b1cb-d2393d63365e

import Mathlib
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_a4.hex_68.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LLineiso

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
theorem _root_.solution (y : (Σ k, ι k) → Ω) {F : MRing ι} {α : K → ℕ} (hF : IsMultiHomog F α)
    (h0 : aeval y F = 0) : F ∈ mCoordIdeal y := by
  classical
  have key : mConeMap y F = C (aeval y F) * ∏ k, (X k : MvPolynomial K Ω) ^ α k := by
    rw [mConeMap, aeval_def, aeval_def, eval₂_eq', eval₂_eq', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have h1 : ∏ p : (Σ k, ι k), (X p.1 : MvPolynomial K Ω) ^ m p = ∏ k, (X k : MvPolynomial K Ω) ^ α k := by
      rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← hF m hm k]
      exact Finset.prod_pow_eq_pow_sum Finset.univ (fun i => m ⟨k, i⟩) (X k : MvPolynomial K Ω)
    simp only [mul_pow, Finset.prod_mul_distrib, h1, map_mul, map_prod, map_pow, eq_intCast, map_intCast,
      mul_assoc]
  show mConeMap y F = 0
  rw [key, h0, map_zero, zero_mul]
end PositivityTheory.UnitarySelfGeneration
