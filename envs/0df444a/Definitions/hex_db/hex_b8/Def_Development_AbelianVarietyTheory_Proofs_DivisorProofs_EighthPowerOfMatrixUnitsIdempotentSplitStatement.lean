-- Prove2me | Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerOfMatrixUnitsIdempotentSplitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerOfMatrixUnitsIdempotentSplitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:55:18.194912+00:00
-- url     : https://prove2.me/theorems/dbb8bdb4-3ea9-5bcb-a930-a7cdae870264
-- title:
--   Eighth Power Of Matrix Units Idempotent Split Statement
-- statement:
--   Definitions and structural lemmas for Eighth Power Of Matrix Units Idempotent Split Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerOfMatrixUnitsIdempotentSplitStatement.lean

import Mathlib
import Definitions.hex_20.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerOfMatrixUnitsIdempotentSplit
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


