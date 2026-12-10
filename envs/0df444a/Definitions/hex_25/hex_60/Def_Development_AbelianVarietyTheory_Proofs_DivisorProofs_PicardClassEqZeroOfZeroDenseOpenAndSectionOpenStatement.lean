-- Prove2me | Definitions.hex_25.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicardClassEqZeroOfZeroDenseOpenAndSectionOpenStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicardClassEqZeroOfZeroDenseOpenAndSectionOpenStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T10:24:40.830675+00:00
-- url     : https://prove2.me/theorems/25601337-44f5-5653-925b-056d4b248e89
-- title:
--   Picard Class Eq Zero Of Zero Dense Open And Section Open Statement
-- statement:
--   Definitions and structural lemmas for Picard Class Eq Zero Of Zero Dense Open And Section Open Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicardClassEqZeroOfZeroDenseOpenAndSectionOpenStatement.lean

import Mathlib
import Definitions.hex_0e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicardClassEqZeroOfZeroDenseOpenAndSectionOpen
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.EndOnTorsion
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


