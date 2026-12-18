-- Prove2me | Definitions.hex_8e.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMonHomIdPow
-- name    : Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMonHomIdPow
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T07:26:07.306041+00:00
-- url     : https://prove2.me/theorems/8ef6d016-7621-5f74-a290-94d22fc30e9b
-- title:
--   Is Mon Hom Id Pow
-- statement:
--   Definitions and structural lemmas for Is Mon Hom Id Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/IsMonHomIdPow.lean

import Mathlib
import Definitions.hex_1c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsHeckeMapLevRefl
import Definitions.hex_81.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForgetIsHeckeOne
import Definitions.hex_b7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped NumberField CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory GlobalTheory.AV GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo
namespace GlobalTheory.DrinLev.HT.MulModel
open GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R}
variable {G : HTGroup p} (L : Link D G)
end GlobalTheory.DrinLev.HT.MulModel


