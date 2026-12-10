-- Prove2me | Definitions.hex_b9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleLocalGeneratorNearFiniteSet
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleLocalGeneratorNearFiniteSet
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T13:31:33.364066+00:00
-- url     : https://prove2.me/theorems/b96320db-8496-5106-881d-aac11a653e08
-- title:
--   Exists Line Bundle Local Generator Near Finite Set
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Local Generator Near Finite Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleLocalGeneratorNearFiniteSet.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsPatch
import Definitions.hex_34.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionFamilyZero
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleLocalSectionFamilyUnitAtPointStatement
import Definitions.hex_37.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleLocalSectionFamilyUnitAtFinitePointsStatement
import Definitions.hex_07.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitGeneratorOfLineBundleLocalSectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Pinch.Semiloc
end GlobalTheory.Pinch.Semiloc


