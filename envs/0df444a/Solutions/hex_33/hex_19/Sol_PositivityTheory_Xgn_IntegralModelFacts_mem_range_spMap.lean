-- Prove2me | solution 1 for PositivityTheory.Xgn.IntegralModelFacts.mem_range_spMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:30:55.815653+00:00
-- url     : https://prove2.me/submissions/4d4e3ac6-a603-4700-9f0e-13579912269f

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_87.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRank
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_65.hex_0a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IntegralModelFacts
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.IntegralModelFacts
namespace PositivityTheory.Xgn.IntegralModelFacts
theorem _root_.solution {O F : Type} [CommRing O] [Field F] (β : O →+* F) (hβ : Function.Injective β)
    (x : Sp O) : x ∈ Set.range (spMap β) ↔ ∀ o : O, o ≠ 0 → o ∉ x.asIdeal := by
  constructor
  · rintro ⟨y, rfl⟩ o ho hmem
    have h1 : β o ∈ (y : PrimeSpectrum F).asIdeal := hmem
    have hp : (y : PrimeSpectrum F).asIdeal.IsPrime := PrimeSpectrum.isPrime (y : PrimeSpectrum F)
    have h2 : (y : PrimeSpectrum F).asIdeal = ⊥ := Ideal.eq_bot_of_prime _
    rw [h2, Ideal.mem_bot] at h1
    exact ho (hβ (by rw [h1, map_zero]))
  · intro hx
    refine ⟨(⟨⊥, Ideal.bot_prime⟩ : PrimeSpectrum F), ?_⟩
    apply PrimeSpectrum.ext
    change Ideal.comap β ⊥ = x.asIdeal
    ext o
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    constructor
    · intro h
      rw [(injective_iff_map_eq_zero β).1 hβ o h]
      exact zero_mem _
    · intro hmem
      by_contra hne
      exact hx o (fun h0 => hne (by rw [h0, map_zero])) hmem
end PositivityTheory.Xgn.IntegralModelFacts
