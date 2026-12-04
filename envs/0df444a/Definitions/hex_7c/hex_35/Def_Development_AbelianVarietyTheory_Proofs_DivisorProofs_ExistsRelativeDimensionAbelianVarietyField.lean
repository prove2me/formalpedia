-- Prove2me | Definitions.hex_7c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelativeDimensionAbelianVarietyField
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelativeDimensionAbelianVarietyField
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T10:27:02.736245+00:00
-- url     : https://prove2.me/theorems/7c355094-2249-5e46-8b1e-a344d33d8d26
-- title:
--   Exists Relative Dimension Abelian Variety Field
-- statement:
--   Definitions and structural lemmas for Exists Relative Dimension Abelian Variety Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRelativeDimensionAbelianVarietyField.lean

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AbVarRelDim
end GlobalTheory.AbVarRelDim


