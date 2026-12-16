-- Prove2me | Definitions.hex_f7.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameCombined
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameCombined
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:28:01.417748+00:00
-- url     : https://prove2.me/theorems/f7e2295c-69e9-56d4-8c4b-cef1dc212343
-- title:
--   Root Origin Frame Combined
-- statement:
--   Definitions and structural lemmas for Root Origin Frame Combined, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginFrameCombined.lean

import Mathlib
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
import Definitions.hex_d4.hex_65.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_RootOriginFrameComparison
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


