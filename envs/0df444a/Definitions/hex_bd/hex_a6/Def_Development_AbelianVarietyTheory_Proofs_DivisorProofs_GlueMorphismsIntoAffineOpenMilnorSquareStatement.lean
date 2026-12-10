-- Prove2me | Definitions.hex_bd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMorphismsIntoAffineOpenMilnorSquareStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMorphismsIntoAffineOpenMilnorSquareStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T05:54:04.357351+00:00
-- url     : https://prove2.me/theorems/bda61677-63b3-560d-8cc9-9936db8e5389
-- title:
--   Glue Morphisms Into Affine Open Milnor Square Statement
-- statement:
--   Definitions and structural lemmas for Glue Morphisms Into Affine Open Milnor Square Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueMorphismsIntoAffineOpenMilnorSquareStatement.lean

import Mathlib
import Definitions.hex_91.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueMorphismsIntoAffineOpenMilnorSquare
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


