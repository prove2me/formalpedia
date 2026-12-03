-- Prove2me | Definitions.hex_e5.hex_5a.Def_Development_WeilBound_CoreStatements_FlagImmersions_TowerRationalWeightBound
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_TowerRationalWeightBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T08:23:49.383218+00:00
-- url     : https://prove2.me/theorems/e55a91fc-564e-5de9-9bde-520a15331285
-- title:
--   Tower Rational Weight Bound
-- statement:
--   Definitions and structural lemmas for Tower Rational Weight Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/TowerRationalWeightBound.lean

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_0b.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralMultilinearStatement
import Definitions.hex_5e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelLogIntegralFormulaStatement
import Definitions.hex_f5.hex_24.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RationalWeightIntegralCoeffsStatement
import Definitions.hex_9e.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_CurveDegreeLinearNefConeStatement
import Definitions.hex_5a.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionDivisorSupportStatement
import Definitions.hex_53.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionSectionBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
namespace RootFieldNumerics.DegB
section Lines
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end Lines
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
section Main
variable (hK : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.KleimanNefFStatement)
  (hE : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)],
    ReciprocityTheory.ChartRestriction.G.AI.I1.ExistsUniqueStatement ℚ ι)
  (hS : ReciprocityTheory.ChartRestriction.G.Geo.DivSuppArithStatement) (II : IntersectionSystem) (hII : IsFullIntersectionSystem II)
include hK hE hS hII
end Main
end RootFieldNumerics.DegB


