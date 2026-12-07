-- Prove2me | Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericFrameAndLocalFramesAllPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericFrameAndLocalFramesAllPlaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:00:21.978594+00:00
-- url     : https://prove2.me/theorems/e1f9eca7-c990-5f64-9418-34d4d24ee2b7
-- title:
--   Exists Generic Frame And Local Frames All Places
-- statement:
--   Definitions and structural lemmas for Exists Generic Frame And Local Frames All Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericFrameAndLocalFramesAllPlaces.lean

import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_a1.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueCentreFunctionFieldPlaceCurveStatement
import Definitions.hex_58.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePlacesCentreOutsideOpenStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Nef
end GlobalTheory.Nef


