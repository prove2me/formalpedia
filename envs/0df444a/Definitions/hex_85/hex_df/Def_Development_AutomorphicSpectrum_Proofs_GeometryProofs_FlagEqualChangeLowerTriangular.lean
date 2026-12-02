-- Prove2me | Definitions.hex_85.hex_df.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagEqualChangeLowerTriangular
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagEqualChangeLowerTriangular
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T12:51:31.408188+00:00
-- url     : https://prove2.me/theorems/85dfeb1b-357b-54e4-9fb8-81b5bf523abe
-- title:
--   Flag Equal Change Lower Triangular
-- statement:
--   Definitions and structural lemmas for Flag Equal Change Lower Triangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlagEqualChangeLowerTriangular.lean

import Mathlib
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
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
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.FlagTri
end GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots.FlagTri


