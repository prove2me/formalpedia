-- Prove2me | solution 1 for PositivityTheory.HtPt.Ma.reg_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:44:44.137206+00:00
-- url     : https://prove2.me/submissions/8d8e6af4-4566-41f1-a9ed-93dfb437741d

import Mathlib
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_28.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalization
import Definitions.hex_92.hex_64.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePoint
import Definitions.hex_a6.hex_22.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_MaBase
import Theorems.hex_84.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_exists_open_mem_regAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar NumberField
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ma
namespace PositivityTheory.HtPt.Ma
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (p : Cpt ξ) (a : Ω), a ∈ regAt ξ p → ∃ U : X.Opens, p.1 ∈ U ∧ ∀ q : Cpt ξ, q.1 ∈ U → a ∈ regAt ξ q :=
  fun _ _ _ ξ p a ha => exists_open_mem_regAt ξ p a ha
end PositivityTheory.HtPt.Ma
