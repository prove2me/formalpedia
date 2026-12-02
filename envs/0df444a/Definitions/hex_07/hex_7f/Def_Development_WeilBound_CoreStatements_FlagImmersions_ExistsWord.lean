-- Prove2me | Definitions.hex_07.hex_7f.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsWord
-- name    : Development_WeilBound_CoreStatements_FlagImmersions_ExistsWord
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T09:45:15.385239+00:00
-- url     : https://prove2.me/theorems/077f51f1-ba34-5531-8fc1-51dacccc11aa
-- title:
--   Exists Word
-- statement:
--   Definitions and structural lemmas for Exists Word, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/ExistsWord.lean

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_be.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LowerBoundOfBaseSetting
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_4e.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHFlProdLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
namespace RootFieldNumerics.HH
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
end RootFieldNumerics.HH


