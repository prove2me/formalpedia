-- Prove2me | Definitions.hex_05.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeLocallyConstantRelDim
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeLocallyConstantRelDim
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T01:07:14.341777+00:00
-- url     : https://prove2.me/theorems/0537686a-7f7d-5ae5-a1ee-989c78c2a739
-- title:
--   Abelian Scheme Locally Constant Rel Dim
-- statement:
--   Definitions and structural lemmas for Abelian Scheme Locally Constant Rel Dim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeLocallyConstantRelDim.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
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
namespace GlobalTheory.DualCon
end GlobalTheory.DualCon


