-- Prove2me | Definitions.hex_19.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfFormallyUnramifiedStandardSmoothSameRelDiStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfFormallyUnramifiedStandardSmoothSameRelDiStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:16:53.724339+00:00
-- url     : https://prove2.me/theorems/19b0852b-069b-59bd-98f7-5fa54fdd1d13
-- title:
--   Etale Of Formally Unramified Standard Smooth Same Rel Di Statement
-- statement:
--   Definitions and structural lemmas for Etale Of Formally Unramified Standard Smooth Same Rel Di Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleOfFormallyUnramifiedStandardSmoothSameRelDiStatement.lean

import Mathlib
import Definitions.hex_85.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfFormallyUnramifiedStandardSmoothSameRelDi
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_9d.hex_78.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsIsoSpMapDnFst
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon GlobalTheory.DualOpen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


