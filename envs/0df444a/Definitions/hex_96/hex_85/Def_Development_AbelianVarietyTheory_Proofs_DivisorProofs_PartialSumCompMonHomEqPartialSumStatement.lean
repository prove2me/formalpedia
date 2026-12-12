-- Prove2me | Definitions.hex_96.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialSumCompMonHomEqPartialSumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialSumCompMonHomEqPartialSumStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:42:01.028855+00:00
-- url     : https://prove2.me/theorems/9685a024-92aa-59c8-a5e1-51e78adb1470
-- title:
--   Partial Sum Comp Mon Hom Eq Partial Sum Statement
-- statement:
--   Definitions and structural lemmas for Partial Sum Comp Mon Hom Eq Partial Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialSumCompMonHomEqPartialSumStatement.lean

import Mathlib
import Definitions.hex_69.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialSumCompMonHomEqPartialSum
import Definitions.hex_5f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSumPolAV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd


