-- Prove2me | Definitions.hex_70.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrFieldValuesDeeperPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrFieldValuesDeeperPoint
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:47:22.306163+00:00
-- url     : https://prove2.me/theorems/702b08f3-075e-5306-a6e4-fdc58a5e45f3
-- title:
--   Exists Complete Dvr Field Values Deeper Point
-- statement:
--   Definitions and structural lemmas for Exists Complete Dvr Field Values Deeper Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteDvrFieldValuesDeeperPoint.lean

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_07.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionCompleteDvrPadicAlgCl
import Definitions.hex_8d.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicMemRangeCompleteDvrPadicAlgCl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ValField
end GlobalTheory.ValField
namespace GlobalTheory.Poinc
end GlobalTheory.Poinc


