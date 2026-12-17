-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.trivFlagMod_of_range_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:35:59.425217+00:00
-- url     : https://prove2.me/submissions/4e013f6c-5a6c-4807-b235-823f3c7d71e0

import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_69.hex_e3.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBound
import Definitions.hex_c4.hex_d4.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_TrivFlagOnHodge
import Definitions.hex_4a.hex_9d.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeLatticeFlagBoundAllPlaces
import Definitions.hex_17.hex_75.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateNormComparison
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_54.hex_23.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__QuotientByFiniteFlatStatement_f78b19e861f50157
import Definitions.hex_77.hex_b8.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Algebra__ZarhinStatement_5859ff56c184faee
import Definitions.hex_52.hex_a3.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_HodgeTateDatumStatement
import Definitions.hex_65.hex_aa.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_OrdinaryCurveStatement
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeTrivialFlagModStatement
import Definitions.hex_28.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TrivFlagModOfDvdStatement
import Definitions.hex_66.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TrivialFlagAtPrimeStatement
import Definitions.hex_62.hex_23.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_PowerSumsVanishAtPlaces
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_94.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TrivFlagOnHodgeOfFargues
import Theorems.hex_6b.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Num_mem_chartRing_of_range_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution {o o' : Type} [CommRing o] [CommRing o'] {Ω : Type} [Field Ω] [Algebra o Ω]
    [Algebra o' Ω] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    (hr : ∀ a : o, algebraMap o Ω a ∈ (algebraMap o' Ω).range) (ϖ : o) (ϖ' : o')
    (hϖ : algebraMap o' Ω ϖ' = algebraMap o Ω ϖ) (x : (Σ k, ι k) → Ω) (N : ℕ) (b : Fin N → K → ℤ)
    (h : TrivFlagMod o ϖ x N b) : TrivFlagMod o' ϖ' x N b := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨g, fun s hs => ?_, fun s t hs ht => ?_⟩
  · obtain ⟨hg, e, he, r, hr', heq⟩ := h1 s hs
    exact ⟨fun i j => mem_chartRing_of_range_le hr _ _ (hg i j), e, mem_chartRing_of_range_le hr _ _ he, r,
      mem_chartRing_of_range_le hr _ _ hr', by rw [hϖ]; exact heq⟩
  · obtain ⟨m, U, Z, hU, hZ, hlow, hdiag, hgs, heq⟩ := h2 s t hs ht
    exact ⟨m, U, Z, fun i j => mem_chartRing_of_range_le hr _ _ (hU i j),
      fun i j => mem_chartRing_of_range_le hr _ _ (hZ i j), hlow, hdiag,
      fun i j => mem_chartRing_of_range_le hr _ _ (hgs i j), by rw [hϖ]; exact heq⟩
end GlobalTheory.CompanionTheory.Ar.Num
