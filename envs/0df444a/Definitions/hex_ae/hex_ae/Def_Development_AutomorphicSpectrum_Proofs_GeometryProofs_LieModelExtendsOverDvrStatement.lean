-- Prove2me | Definitions.hex_ae.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExtendsOverDvrStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExtendsOverDvrStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T11:19:31.433742+00:00
-- url     : https://prove2.me/theorems/aeae922a-2fb2-5905-9f9f-8727a0434349
-- title:
--   Lie Model Extends Over Dvr Statement
-- statement:
--   Definitions and structural lemmas for Lie Model Extends Over Dvr Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelExtendsOverDvrStatement.lean

import Mathlib
import Definitions.hex_43.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExtendsOverDvr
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


