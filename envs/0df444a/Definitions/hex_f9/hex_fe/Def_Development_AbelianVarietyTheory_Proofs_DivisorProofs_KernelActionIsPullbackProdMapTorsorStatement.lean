-- Prove2me | Definitions.hex_f9.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelActionIsPullbackProdMapTorsorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelActionIsPullbackProdMapTorsorStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T06:25:59.038589+00:00
-- url     : https://prove2.me/theorems/f9fe4e45-6295-586c-9804-469804d794c5
-- title:
--   Kernel Action Is Pullback Prod Map Torsor Statement
-- statement:
--   Definitions and structural lemmas for Kernel Action Is Pullback Prod Map Torsor Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelActionIsPullbackProdMapTorsorStatement.lean

import Mathlib
import Definitions.hex_74.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelActionIsPullbackProdMapTorsor
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_24.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharacter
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


