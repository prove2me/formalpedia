-- Prove2me | Definitions.hex_1c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyTrivialOfQuotientPullbackTrivial
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyTrivialOfQuotientPullbackTrivial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:56:11.594159+00:00
-- url     : https://prove2.me/theorems/1c94cc09-1bb6-5c9b-b7eb-6b522d995357
-- title:
--   Additive Family Trivial Of Quotient Pullback Trivial
-- statement:
--   Definitions and structural lemmas for Additive Family Trivial Of Quotient Pullback Trivial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFamilyTrivialOfQuotientPullbackTrivial.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_da.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualAbelianSchemePoincareStatement
import Definitions.hex_f4.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomOfClassifying
import Definitions.hex_37.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeIsIsoOfMonoSameDimension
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
namespace GlobalTheory.DualInjPull
end GlobalTheory.DualInjPull


