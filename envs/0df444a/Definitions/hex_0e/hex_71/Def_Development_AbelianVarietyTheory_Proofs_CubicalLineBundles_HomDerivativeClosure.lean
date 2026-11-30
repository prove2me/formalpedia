-- Prove2me | Definitions.hex_0e.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivativeClosure
-- name    : Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomDerivativeClosure
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T09:08:40.13015+00:00
-- url     : https://prove2.me/theorems/0e713069-ae1b-44f6-a652-d929660a024e
-- title:
--   Hom Derivative Closure
-- statement:
--   Definitions and structural lemmas for Hom Derivative Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/HomDerivativeClosure.lean

import Mathlib
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieCombOneIffComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open scoped CategoryTheory.Obj UpperHalfPlane
namespace GlobalTheory.HomDerivative
end GlobalTheory.HomDerivative


