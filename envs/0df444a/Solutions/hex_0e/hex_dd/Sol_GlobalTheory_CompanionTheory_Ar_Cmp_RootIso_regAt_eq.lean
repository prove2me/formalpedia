-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.RootIso.regAt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:01:09.978252+00:00
-- url     : https://prove2.me/submissions/b04ad96d-15b1-46c7-93be-df2fc7a5d4cb

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_21.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DegreeLatticeQuotientFormsStatement
import Definitions.hex_64.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagVectorBundleTransportStatement
import Definitions.hex_be.hex_80.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionNormIsomorphicLinesStatement
import Definitions.hex_ea.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptIsoCompare
import Theorems.hex_5b.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_stalkMap_bijective
import Theorems.hex_f7.hex_12.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RootIso_genMap_stalk
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
theorem _root_.solution (e : X' ≅ X) {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω) ⟶ X'}
    (hξ : ξ' ≫ e.hom = ξ) (q : Cpt ξ') (h : genPt ξ ⤳ e.hom q.1) :
    regAt ξ' q = regAt ξ ⟨e.hom q.1, h⟩ := by
  subst hξ
  ext a
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨t, rfl⟩ := (stalkMap_bijective e q.1).2 s
    exact ⟨t, (genMap_stalk ξ' e.hom q h t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, genMap_stalk ξ' e.hom q h t⟩
end GlobalTheory.CompanionTheory.Ar.Cmp.RootIso
