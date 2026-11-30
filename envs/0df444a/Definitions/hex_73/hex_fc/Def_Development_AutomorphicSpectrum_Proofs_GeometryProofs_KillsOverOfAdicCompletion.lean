-- Prove2me | Definitions.hex_73.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KillsOverOfAdicCompletion
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_KillsOverOfAdicCompletion
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:08:25.357911+00:00
-- url     : https://prove2.me/theorems/73fcf70f-6343-5cfe-b4a1-ea5c0af08dd1
-- title:
--   Kills Over Of Adic Completion
-- statement:
--   Definitions and structural lemmas for Kills Over Of Adic Completion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/KillsOverOfAdicCompletion.lean

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f8.hex_37.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EqZeroOfMemMapPow
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_c7.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpecialMapFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.KillsAdic
variable {S : Scheme.{0}} {X : Type} [AddCommGroup X]
end GlobalTheory.CompanionTheory.Ar.KillsAdic


