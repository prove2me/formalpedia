-- Prove2me | Definitions.hex_8d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusFiniteIdentityPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusFiniteIdentityPoints
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:48:03.657929+00:00
-- url     : https://prove2.me/theorems/8d0d8db6-6537-520e-9173-097a6662300a
-- title:
--   Frobenius Finite Identity Points
-- statement:
--   Definitions and structural lemmas for Frobenius Finite Identity Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusFiniteIdentityPoints.lean

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.CurveRootGeometry.FrobFin
end GlobalTheory.CurveRootGeometry.FrobFin
end


