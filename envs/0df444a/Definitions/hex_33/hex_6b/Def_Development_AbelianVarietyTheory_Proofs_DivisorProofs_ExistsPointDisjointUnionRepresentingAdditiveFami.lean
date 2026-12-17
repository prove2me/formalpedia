-- Prove2me | Definitions.hex_33.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointDisjointUnionRepresentingAdditiveFami
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointDisjointUnionRepresentingAdditiveFami
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:50:52.347734+00:00
-- url     : https://prove2.me/theorems/336b4889-3977-5be5-b70b-7065a9f217be
-- title:
--   Exists Point Disjoint Union Representing Additive Fami
-- statement:
--   Definitions and structural lemmas for Exists Point Disjoint Union Representing Additive Fami, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPointDisjointUnionRepresentingAdditiveFami.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvcCompOfIso
import Definitions.hex_44.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionWhiskerLeftRangePreimageSnd
import Definitions.hex_a5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardEqZeroOfTrivialOnDisjointCoverStatement
import Definitions.hex_f7.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfHasRepUnit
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.DualCon.ProdGlue
end GlobalTheory.DualCon.ProdGlue


