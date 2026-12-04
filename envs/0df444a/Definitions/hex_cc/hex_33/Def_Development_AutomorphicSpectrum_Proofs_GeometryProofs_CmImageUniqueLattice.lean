-- Prove2me | Definitions.hex_cc.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmImageUniqueLattice
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmImageUniqueLattice
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:49:28.634114+00:00
-- url     : https://prove2.me/theorems/cc33666b-5f28-58a7-a5fb-3443fb9b15d8
-- title:
--   Cm Image Unique Lattice
-- statement:
--   Definitions and structural lemmas for Cm Image Unique Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmImageUniqueLattice.lean

import Mathlib
import Definitions.hex_d7.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCMFrame
import Definitions.hex_01.hex_9f.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_DualMapCompAlgebraMap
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


