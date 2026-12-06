-- Prove2me | Definitions.hex_52.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsOrthogonalLocalBasisStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsOrthogonalLocalBasisStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:06:34.97268+00:00
-- url     : https://prove2.me/theorems/5230db06-68cf-5a9a-8afa-7f0fe1e24007
-- title:
--   Exists Orthogonal Local Basis Statement
-- statement:
--   Definitions and structural lemmas for Exists Orthogonal Local Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ExistsOrthogonalLocalBasisStatement.lean

import Mathlib
import Definitions.hex_c5.hex_31.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsOrthogonalLocalBasis
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder


