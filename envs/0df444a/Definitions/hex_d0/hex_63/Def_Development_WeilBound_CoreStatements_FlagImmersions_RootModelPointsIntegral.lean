-- Prove2me | Definitions.hex_d0.hex_63.Def_Development_WeilBound_CoreStatements_FlagImmersions_RootModelPointsIntegral
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_RootModelPointsIntegral
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:28:14.311736+00:00
-- url     : https://prove2.me/theorems/d0631c0b-0a6a-5fa0-8fa6-f3e16a273975
-- title:
--   Root Model Points Integral
-- statement:
--   Definitions and structural lemmas for Root Model Points Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RootModelPointsIntegral.lean

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_0b.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralMultilinearStatement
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
namespace RootFieldNumerics.GeoComb
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}
def cf (lam : Wt Ψ N) (s : ℝ) : Option (Ψ × Fin N) → ℝ
  | some r => -lam r.1 r.2
  | none => s
end RootFieldNumerics.GeoComb
namespace RootFieldNumerics
open GeoComb
end RootFieldNumerics


