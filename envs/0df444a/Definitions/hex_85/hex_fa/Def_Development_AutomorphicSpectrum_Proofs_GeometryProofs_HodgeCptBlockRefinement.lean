-- Prove2me | Definitions.hex_85.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBlockRefinement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptBlockRefinement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T12:30:40.713585+00:00
-- url     : https://prove2.me/theorems/85faa5fb-6b9d-5b35-9387-0604c299d72b
-- title:
--   Hodge Cpt Block Refinement
-- statement:
--   Definitions and structural lemmas for Hodge Cpt Block Refinement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCptBlockRefinement.lean

import Mathlib
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b8.hex_26.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact
import Definitions.hex_89.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeTensorPowerLineBundleStatement
import Definitions.hex_d7.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBlockRefinementLinesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar
end GlobalTheory.CompanionTheory.Ar


