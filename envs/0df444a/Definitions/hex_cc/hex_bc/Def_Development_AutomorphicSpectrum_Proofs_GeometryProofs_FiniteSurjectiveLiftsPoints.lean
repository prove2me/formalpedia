-- Prove2me | Definitions.hex_cc.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteSurjectiveLiftsPoints
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteSurjectiveLiftsPoints
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T09:31:18.627449+00:00
-- url     : https://prove2.me/theorems/ccbc1e31-edaf-570a-abe3-98887c67dee5
-- title:
--   Finite Surjective Lifts Points
-- statement:
--   Definitions and structural lemmas for Finite Surjective Lifts Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FiniteSurjectiveLiftsPoints.lean

import Mathlib
import Definitions.hex_68.hex_76.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FiniteSurjectivePointLift
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
namespace GlobalTheory.CompanionTheory.Ar.TorusUnif
end GlobalTheory.CompanionTheory.Ar.TorusUnif


