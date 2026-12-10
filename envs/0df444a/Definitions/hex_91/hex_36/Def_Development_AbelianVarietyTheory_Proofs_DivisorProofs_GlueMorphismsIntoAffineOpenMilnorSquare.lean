-- Prove2me | Definitions.hex_91.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMorphismsIntoAffineOpenMilnorSquare
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMorphismsIntoAffineOpenMilnorSquare
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T05:04:02.105316+00:00
-- url     : https://prove2.me/theorems/91367182-714c-5bd1-abe6-7d02bd92718b
-- title:
--   Glue Morphisms Into Affine Open Milnor Square
-- statement:
--   Definitions and structural lemmas for Glue Morphisms Into Affine Open Milnor Square, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueMorphismsIntoAffineOpenMilnorSquare.lean

import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.DualOpen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.DualOpen
end GlobalTheory.DualOpen


