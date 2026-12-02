-- Prove2me | Definitions.hex_7a.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompleteDvrLieModelLattice
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CompleteDvrLieModelLattice
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T18:05:31.409952+00:00
-- url     : https://prove2.me/theorems/7ab66df3-7832-52de-a6db-55e2e3dfe561
-- title:
--   Complete Dvr Lie Model Lattice
-- statement:
--   Definitions and structural lemmas for Complete Dvr Lie Model Lattice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CompleteDvrLieModelLattice.lean

import Mathlib
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open AlgebraicGeometry CategoryTheory
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar


