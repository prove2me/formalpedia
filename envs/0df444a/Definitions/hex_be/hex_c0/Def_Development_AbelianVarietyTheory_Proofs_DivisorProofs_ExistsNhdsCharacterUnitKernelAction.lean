-- Prove2me | Definitions.hex_be.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNhdsCharacterUnitKernelAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNhdsCharacterUnitKernelAction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T08:37:30.729498+00:00
-- url     : https://prove2.me/theorems/bec02493-b075-5638-830b-1503a5d6e1f8
-- title:
--   Exists Nhds Character Unit Kernel Action
-- statement:
--   Definitions and structural lemmas for Exists Nhds Character Unit Kernel Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNhdsCharacterUnitKernelAction.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_24.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacter
import Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelActionIsPullbackProdMapTorsorStatement
import Definitions.hex_b6.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelActionTripleOverlapStatement
import Definitions.hex_fe.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyTrivialUnitCocycleSchemeStatement
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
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
open GlobalTheory.CharKer
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CharKer
end GlobalTheory.CharKer


