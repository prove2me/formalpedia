-- Prove2me | Definitions.hex_41.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusKernelPrimeQuotientStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusKernelPrimeQuotientStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:29:26.173567+00:00
-- url     : https://prove2.me/theorems/415f7fe9-1b0c-5b37-88eb-eb95f63f9609
-- title:
--   Torus Kernel Prime Quotient Statement
-- statement:
--   Definitions and structural lemmas for Torus Kernel Prime Quotient Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TorusKernelPrimeQuotientStatement.lean

import Mathlib
import Definitions.hex_8d.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusKernelPrimeQuotient
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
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


