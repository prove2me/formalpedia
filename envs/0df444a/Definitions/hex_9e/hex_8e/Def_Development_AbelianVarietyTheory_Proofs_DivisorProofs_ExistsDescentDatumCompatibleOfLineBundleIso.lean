-- Prove2me | Definitions.hex_9e.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumCompatibleOfLineBundleIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentDatumCompatibleOfLineBundleIso
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T06:20:49.702924+00:00
-- url     : https://prove2.me/theorems/9e8e3552-457f-573a-a726-03250a791046
-- title:
--   Exists Descent Datum Compatible Of Line Bundle Iso
-- statement:
--   Definitions and structural lemmas for Exists Descent Datum Compatible Of Line Bundle Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDescentDatumCompatibleOfLineBundleIso.lean

import Mathlib
import Definitions.hex_75.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZbLeftWhiskerRight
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
open GlobalTheory.LBDescent GlobalTheory.DescNorm
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.LBDescent
end GlobalTheory.LBDescent


