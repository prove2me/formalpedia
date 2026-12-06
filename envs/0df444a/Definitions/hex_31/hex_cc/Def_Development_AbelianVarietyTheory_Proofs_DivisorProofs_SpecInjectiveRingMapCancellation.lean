-- Prove2me | Definitions.hex_31.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecInjectiveRingMapCancellation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecInjectiveRingMapCancellation
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:24:44.146491+00:00
-- url     : https://prove2.me/theorems/31ccda08-5412-519c-b653-3bd24afa1778
-- title:
--   Spec Injective Ring Map Cancellation
-- statement:
--   Definitions and structural lemmas for Spec Injective Ring Map Cancellation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecInjectiveRingMapCancellation.lean

import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_9a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalSectionAtRingPointSpMapCompRestrictStalkStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.NeronCurve GlobalTheory.Nef
open GlobalTheory.Twist (resM)
open scoped CategoryTheory.Obj RatFunc
namespace GlobalTheory.Nef
end GlobalTheory.Nef


