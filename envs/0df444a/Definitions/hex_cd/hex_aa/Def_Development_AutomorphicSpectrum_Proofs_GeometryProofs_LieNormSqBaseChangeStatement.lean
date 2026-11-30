-- Prove2me | Definitions.hex_cd.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieNormSqBaseChangeStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieNormSqBaseChangeStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T11:26:10.238145+00:00
-- url     : https://prove2.me/theorems/cdaaf40c-b634-52b0-8d38-8f48f2711a0f
-- title:
--   Lie Norm Sq Base Change Statement
-- statement:
--   Definitions and structural lemmas for Lie Norm Sq Base Change Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieNormSqBaseChangeStatement.lean

import Mathlib
import Definitions.hex_eb.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieNormSqBaseChange
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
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
open Matrix GlobalTheory GlobalTheory.CM GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder


