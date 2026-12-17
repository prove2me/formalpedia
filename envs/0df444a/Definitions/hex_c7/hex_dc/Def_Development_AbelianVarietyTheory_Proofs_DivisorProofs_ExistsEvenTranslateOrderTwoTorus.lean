-- Prove2me | Definitions.hex_c7.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenTranslateOrderTwoTorus
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenTranslateOrderTwoTorus
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:59:55.868724+00:00
-- url     : https://prove2.me/theorems/c7dc8e5b-a35e-5756-8b89-7b8c1ecc0732
-- title:
--   Exists Even Translate Order Two Torus
-- statement:
--   Definitions and structural lemmas for Exists Even Translate Order Two Torus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenTranslateOrderTwoTorus.lean

import Mathlib
import Definitions.hex_ec.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitClosed
import Definitions.hex_ea.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionSplitClosedFibreRationalTwoStatement
import Definitions.hex_94.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBaseChangeSemiAbelianCubicalPolarisedDataStatement
import Definitions.hex_cd.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenTranslateTwoTorsionSplitClosedFibreStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


