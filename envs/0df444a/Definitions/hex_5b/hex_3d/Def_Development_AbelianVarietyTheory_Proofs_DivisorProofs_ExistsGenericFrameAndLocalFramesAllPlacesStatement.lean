-- Prove2me | Definitions.hex_5b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericFrameAndLocalFramesAllPlacesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericFrameAndLocalFramesAllPlacesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:20:48.246073+00:00
-- url     : https://prove2.me/theorems/5b3d7bad-54f9-548b-bc21-8b40b9d1735b
-- title:
--   Exists Generic Frame And Local Frames All Places Statement
-- statement:
--   Definitions and structural lemmas for Exists Generic Frame And Local Frames All Places Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericFrameAndLocalFramesAllPlacesStatement.lean

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericFrameAndLocalFramesAllPlaces
import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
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


