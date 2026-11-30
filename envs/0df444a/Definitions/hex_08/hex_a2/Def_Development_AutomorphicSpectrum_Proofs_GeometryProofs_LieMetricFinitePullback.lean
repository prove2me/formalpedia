-- Prove2me | Definitions.hex_08.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricFinitePullback
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricFinitePullback
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:26.594165+00:00
-- url     : https://prove2.me/theorems/08a2aefc-bd28-5513-8338-b64687352f22
-- title:
--   Lie Metric Finite Pullback
-- statement:
--   Definitions and structural lemmas for Lie Metric Finite Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieMetricFinitePullback.lean

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_89.hex_13.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationContinuous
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
namespace GlobalTheory.CompanionTheory.Ar.TorusUnif
end GlobalTheory.CompanionTheory.Ar.TorusUnif


