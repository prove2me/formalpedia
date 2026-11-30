-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.llRep_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:02:24.185708+00:00
-- url     : https://prove2.me/submissions/2a42a89e-ad11-4a58-ab91-5acac8b8a04a

import Mathlib
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_a4.hex_68.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LLineiso
import Theorems.hex_51.hex_71.Thm_PositivityTheory_UnitarySelfGeneration_ll_mul
import Theorems.hex_c0.hex_87.Thm_PositivityTheory_UnitarySelfGeneration_ll_sub
import Theorems.hex_16.hex_15.Thm_PositivityTheory_UnitarySelfGeneration_ll_mon
import Theorems.hex_57.hex_09.Thm_PositivityTheory_UnitarySelfGeneration_ll_mon_notMem
import Theorems.hex_43.hex_30.Thm_PositivityTheory_UnitarySelfGeneration_ll_mem_of_zero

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
theorem _root_.solution {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} {W : Ideal (MRing ι)} (hW : W.IsPrime)
    (hPW : mCoordIdeal y ≤ W) (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ W) {s : Ω} {F G : MRing ι} {α β : K → ℕ}
    (h : LlRep y c s F α) (h' : LlRep y c s G β) (hF : F ∈ W) : G ∈ W := by
  have h1 : F * llMon c β - llMon c α * G ∈ W := by
    refine hPW (ll_mem_of_zero y (ll_sub (ll_mul h.1 (ll_mon c β)) (ll_mul (ll_mon c α) h'.1)) ?_)
    rw [map_sub, map_mul, map_mul, h.2, h'.2]
    ring
  have h2 : llMon c α * G ∈ W := by
    have := W.sub_mem (W.mul_mem_right (llMon c β) hF) h1
    simpa using this
  exact (hW.mem_or_mem h2).resolve_left (ll_mon_notMem hW c hc α)
end PositivityTheory.UnitarySelfGeneration
