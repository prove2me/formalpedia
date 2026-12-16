-- Prove2me | Definitions.hex_3b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixUnitsExtendNormalNoetherianStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixUnitsExtendNormalNoetherianStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:58:33.568217+00:00
-- url     : https://prove2.me/theorems/3b9b10aa-cb90-5d50-8073-fef4f5ac2442
-- title:
--   Exists Matrix Units Extend Normal Noetherian Statement
-- statement:
--   Definitions and structural lemmas for Exists Matrix Units Extend Normal Noetherian Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMatrixUnitsExtendNormalNoetherianStatement.lean

import Mathlib
import Definitions.hex_cd.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMatrixUnitsExtendNormalNoetherian
import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_5a.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianDirectFactorOfIdempotentStatement
import Definitions.hex_03.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLineBundleEighthPowerIsoPowStatement
import Definitions.hex_1d.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiAbelianHomExtensionHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


