-- Prove2me | Definitions.hex_ef.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameNonarchimedean
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginFrameNonarchimedean
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T14:54:18.785209+00:00
-- url     : https://prove2.me/theorems/ef684738-a4d1-5c15-a55e-18b25eb2312c
-- title:
--   Root Origin Frame Nonarchimedean
-- statement:
--   Definitions and structural lemmas for Root Origin Frame Nonarchimedean, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginFrameNonarchimedean.lean

import Mathlib
import Definitions.hex_28.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFrameVec
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_68.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_VVAlgNonneg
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
namespace GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots
end GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Roots


