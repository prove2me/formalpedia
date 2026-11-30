-- Prove2me | Definitions.hex_1a.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreProductAffineChartStatement
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreProductAffineChartStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T12:53:58.003802+00:00
-- url     : https://prove2.me/theorems/1a333056-d28a-44bc-9e24-dc62a91bcd89
-- title:
--   Segre Product Affine Chart Statement
-- statement:
--   Definitions and structural lemmas for Segre Product Affine Chart Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SegreProductAffineChartStatement.lean

import Mathlib
import Definitions.hex_cf.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreProductAffineChart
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


