-- Prove2me | Definitions.hex_08.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateWeilLocal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateWeilLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:57:53.652393+00:00
-- url     : https://prove2.me/theorems/08912626-d7a8-5456-8bce-3d2992adda91
-- title:
--   Hodge Tate Weil Local
-- statement:
--   Definitions and structural lemmas for Hodge Tate Weil Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateWeilLocal.lean

import Mathlib
import Definitions.hex_e2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranslA
import Definitions.hex_12.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateSimilitudeHeckeTranslateLatticeSystem
import Definitions.hex_91.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentHomQuotientGaloisGroupScheme
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGrpPullbackDescentAlongGaloisCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.UPel.HT.HeckeAd
noncomputable section
namespace GlobalTheory.UPel.HT.HeckeAd.TateTranslAt
open GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.Hecke.TateTransl GlobalTheory.UPel.HT.HeckeAd.TateTranslSys
end GlobalTheory.UPel.HT.HeckeAd.TateTranslAt
namespace GlobalTheory.UPel.HT.HeckeAd
end GlobalTheory.UPel.HT.HeckeAd


