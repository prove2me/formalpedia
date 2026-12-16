-- Prove2me | Definitions.hex_6d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectionsEighthPowerGrpObjStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectionsEighthPowerGrpObjStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:31:23.65977+00:00
-- url     : https://prove2.me/theorems/6dbe28a9-9efb-53d2-bf94-10d426a7edac
-- title:
--   Exists Injections Eighth Power Grp Obj Statement
-- statement:
--   Definitions and structural lemmas for Exists Injections Eighth Power Grp Obj Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInjectionsEighthPowerGrpObjStatement.lean

import Mathlib
import Definitions.hex_ef.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectionsEighthPowerGrpObj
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


