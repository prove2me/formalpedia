-- Prove2me | Definitions.hex_ad.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectivePointImageReducedStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectivePointImageReducedStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:53:10.781417+00:00
-- url     : https://prove2.me/theorems/ad7c623b-2462-5335-9df7-c5fd6c866f99
-- title:
--   Projective Point Image Reduced Statement
-- statement:
--   Definitions and structural lemmas for Projective Point Image Reduced Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProjectivePointImageReducedStatement.lean

import Mathlib
import Definitions.hex_c7.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectivePointImageReduced
import Mathlib
import Definitions.hex_45.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartPoint
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace valR)
open ReciprocityTheory.ChartRestriction.G.Geo.ResK
open GlobalTheory.ProjSpace GlobalTheory.Points GlobalTheory.TuplePoint GlobalTheory.CompanionTheory.Ar.SncRes


