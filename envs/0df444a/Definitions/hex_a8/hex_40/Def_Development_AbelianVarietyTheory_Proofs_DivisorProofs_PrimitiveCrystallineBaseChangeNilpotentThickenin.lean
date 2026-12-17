-- Prove2me | Definitions.hex_a8.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveCrystallineBaseChangeNilpotentThickenin
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveCrystallineBaseChangeNilpotentThickenin
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T05:42:33.835087+00:00
-- url     : https://prove2.me/theorems/a840055b-67bb-53f4-af37-b23b0a912189
-- title:
--   Primitive Crystalline Base Change Nilpotent Thickenin
-- statement:
--   Definitions and structural lemmas for Primitive Crystalline Base Change Nilpotent Thickenin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveCrystallineBaseChangeNilpotentThickenin.lean

import Mathlib
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_7a.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineFrobeniusSemilinearBijectiveStatement
import Definitions.hex_04.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftSemiBijectiveOfExactLarge
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
end GlobalTheory


