-- Prove2me | Definitions.hex_0d.hex_53.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescentStatement
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescentStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T19:27:21.994089+00:00
-- url     : https://prove2.me/theorems/0d539d04-d19a-566f-b9c8-7c512121cd60
-- title:
--   Norm Line Bundle Descent Statement
-- statement:
--   Definitions and structural lemmas for Norm Line Bundle Descent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NormLineBundleDescentStatement.lean

import Mathlib
import Definitions.hex_02.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormLineBundleDescent
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
attribute [local instance] Over.cartesianMonoidalCategory


