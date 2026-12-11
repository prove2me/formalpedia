-- Prove2me | Definitions.hex_9a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointTransferThroughCommonGrpPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointTransferThroughCommonGrpPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:17:48.888316+00:00
-- url     : https://prove2.me/theorems/9a4da60b-3405-5076-b330-289935992a05
-- title:
--   Torsion Point Transfer Through Common Grp Pullback
-- statement:
--   Definitions and structural lemmas for Torsion Point Transfer Through Common Grp Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionPointTransferThroughCommonGrpPullback.lean

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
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
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.PtTrans
end GlobalTheory.PtTrans


