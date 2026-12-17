-- Prove2me | Definitions.hex_60.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointDisjointUnionRepresentingFamilyUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointDisjointUnionRepresentingFamilyUnique
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:52:44.292516+00:00
-- url     : https://prove2.me/theorems/60814c55-9277-573c-9a0e-fe749c511bd3
-- title:
--   Point Disjoint Union Representing Family Unique
-- statement:
--   Definitions and structural lemmas for Point Disjoint Union Representing Family Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PointDisjointUnionRepresentingFamilyUnique.lean

import Mathlib
import Definitions.hex_f7.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfHasRepUnit
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvcCompOfIso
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
namespace GlobalTheory.DualCon.ProdGlue
end GlobalTheory.DualCon.ProdGlue


