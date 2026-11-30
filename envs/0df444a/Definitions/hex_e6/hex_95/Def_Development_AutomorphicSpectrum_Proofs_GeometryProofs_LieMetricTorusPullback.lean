-- Prove2me | Definitions.hex_e6.hex_95.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricTorusPullback
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricTorusPullback
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:10:46.575276+00:00
-- url     : https://prove2.me/theorems/e6955311-c128-59ab-a32e-0fd75d75314e
-- title:
--   Lie Metric Torus Pullback
-- statement:
--   Definitions and structural lemmas for Lie Metric Torus Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieMetricTorusPullback.lean

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.TorusUnif.GramPos
end GlobalTheory.CompanionTheory.Ar.TorusUnif.GramPos


