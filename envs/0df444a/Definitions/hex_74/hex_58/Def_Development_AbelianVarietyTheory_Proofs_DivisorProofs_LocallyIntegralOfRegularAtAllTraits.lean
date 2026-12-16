-- Prove2me | Definitions.hex_74.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyIntegralOfRegularAtAllTraits
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyIntegralOfRegularAtAllTraits
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:18:52.440366+00:00
-- url     : https://prove2.me/theorems/74586336-7a37-5d5c-aaea-1fd532ee6e4c
-- title:
--   Locally Integral Of Regular At All Traits
-- statement:
--   Definitions and structural lemmas for Locally Integral Of Regular At All Traits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyIntegralOfRegularAtAllTraits.lean

import Mathlib
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_5d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageGenericBaseChangeModificatioStatement
import Definitions.hex_ba.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralElementAffineSectionGeneratedStatement
import Definitions.hex_ed.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValueIsIntegralOfIntegralAtPointsStatement
import Definitions.hex_53.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAtClosedFibreOfRegularAtAllTraitsStatement
import Definitions.hex_4f.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralSectionEverywhereOfClosedFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


