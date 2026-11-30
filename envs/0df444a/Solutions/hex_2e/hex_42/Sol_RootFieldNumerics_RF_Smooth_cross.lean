-- Prove2me | solution 1 for RootFieldNumerics.RF.Smooth.cross
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:31:36.087962+00:00
-- url     : https://prove2.me/submissions/38c21ce8-2188-463f-ae74-6b3db85a5f5e

import Definitions.hex_c9.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemOfAevalEqZero
import Definitions.hex_50.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPlaceWeightConjInvariantStatement
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_ba.hex_ba.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsUnitMetric
import Theorems.hex_e6.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_Flat_UnitChart_mConeMap_homog


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.UnitChart
open RootFieldNumerics RootFieldNumerics.RF RootFieldNumerics.RF.Smooth
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
variable {Ω : Type} [Field Ω]
namespace RootFieldNumerics.RF.Smooth
theorem _root_.solution {y : (Σ k, J k) → Ω} {a : K → ℤ} {c₀ : Ω} {g h g' h' : MRing J} {dg dh dg' dh' : K → ℕ}
    (H : Pres y a c₀ g h dg dh) (H' : Pres y a c₀ g' h' dg' dh') {w : (Σ k, J k) → ℂ}
    (hw : w ∈ mcPts (mCoordIdeal y)) : evC w g * evC w h' = evC w g' * evC w h := by
  obtain ⟨hg, hh, hgh, hy⟩ := H
  obtain ⟨hg', hh', hgh', hy'⟩ := H'
  have hdeg : ∀ k, dg k + dh' k = dg' k + dh k := fun k => by
    have h1 := hgh k
    have h2 := hgh' k
    omega
  have hP : (∏ k, (X k : MvPolynomial K Ω) ^ dg k) * ∏ k, X k ^ dh' k =
      (∏ k, X k ^ dg' k) * ∏ k, X k ^ dh k := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [← pow_add, hdeg]
  have hmem : g * h' - g' * h ∈ mCoordIdeal y := by
    rw [mCoordIdeal, RingHom.mem_ker, map_sub, map_mul, map_mul, mConeMap_homog y hg,
      mConeMap_homog y hh', mConeMap_homog y hg', mConeMap_homog y hh, hy, hy', sub_eq_zero]
    simp only [map_mul]
    linear_combination (C c₀ * C ((aeval y) h) * C ((aeval y) h')) * hP
  have h0 := hw.2 _ hmem
  have h1 : evC w (g * h' - g' * h) = 0 := h0
  simp only [evC, map_sub, map_mul] at h1 ⊢
  exact sub_eq_zero.1 h1
end RootFieldNumerics.RF.Smooth
