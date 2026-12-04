-- Prove2me | Definitions.hex_fc.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChowlaSelbergPeriodStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChowlaSelbergPeriodStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:46:33.392561+00:00
-- url     : https://prove2.me/theorems/fc4c19d3-65d2-5d3e-a856-cd65672dbc1e
-- title:
--   Chowla Selberg Period Statement
-- statement:
--   Definitions and structural lemmas for Chowla Selberg Period Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChowlaSelbergPeriodStatement.lean

import Mathlib
import Definitions.hex_40.hex_06.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChowlaSelbergPeriod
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


