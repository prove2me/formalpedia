-- Prove2me | Definitions.hex_2f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelDimUniqueOfIsoGrp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelDimUniqueOfIsoGrp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T01:08:17.374845+00:00
-- url     : https://prove2.me/theorems/2fe9b952-93ef-56d8-8a3c-3b07915e3f3b
-- title:
--   Rel Dim Unique Of Iso Grp
-- statement:
--   Definitions and structural lemmas for Rel Dim Unique Of Iso Grp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelDimUniqueOfIsoGrp.lean

import Mathlib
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
end GlobalTheory


