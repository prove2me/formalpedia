-- Prove2me | Definitions.hex_74.hex_69.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XRootnumDual
-- name    : Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XRootnumDual
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T04:06:13.730494+00:00
-- url     : https://prove2.me/theorems/7469386e-4001-5b50-8e22-8fe4e13049b8
-- title:
--   XRootnum Dual
-- statement:
--   Definitions and structural lemmas for XRootnum Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/XRootnumDual.lean

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_12.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PScalarQuotient
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_5e.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagDifferenceStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBundleChainStatement
import Definitions.hex_c3.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagComparisonStatement
import Definitions.hex_5c.hex_72.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleBaseExtensionStatement
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_20.hex_d6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullLine
import Definitions.hex_8b.hex_f2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullPreserve
import Definitions.hex_43.hex_11.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlagframeDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
namespace PositivityTheory.Xgn.A_rootnum_dual
section Lists
variable {K : Type*} {σ : Type*}
end Lists
section Numbers
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
end Numbers
section Lattices
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {V V₁ : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
end Lattices
section Bundles
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω]
  [Algebra O Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {x : (Σ k, ι k) → Ω} {N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V]
  {V₁ : Type} [AddCommGroup V₁] [Module Ω V₁] {β : V →ₗ[Ω] V₁ →ₗ[Ω] Ω}
end Bundles
end PositivityTheory.Xgn.A_rootnum_dual


