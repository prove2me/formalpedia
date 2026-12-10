-- Prove2me | Definitions.hex_cb.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueOpenChartsAdditiveFamiliesRepresenting
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlueOpenChartsAdditiveFamiliesRepresenting
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T05:06:40.762009+00:00
-- url     : https://prove2.me/theorems/cb3c380d-b303-5245-bef8-7d84ad00f4d0
-- title:
--   Glue Open Charts Additive Families Representing
-- statement:
--   Definitions and structural lemmas for Glue Open Charts Additive Families Representing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlueOpenChartsAdditiveFamiliesRepresenting.lean

import Mathlib
import Definitions.hex_10.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WhiskerLeftEqLift
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullLiftOneEqZero
import Definitions.hex_f8.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullUnitEqZero
import Definitions.hex_23.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentableOver
import Definitions.hex_00.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeomPointThrough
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.PicGlue Opposite
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PicGlue
end GlobalTheory.PicGlue


