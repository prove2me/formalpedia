-- Prove2me | Definitions.hex_a0.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPIsogenyTargetOfPointPairFieldExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPIsogenyTargetOfPointPairFieldExtension
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T07:29:05.662196+00:00
-- url     : https://prove2.me/theorems/a0dc9284-f4ba-54b3-bf3d-9f8207e30656
-- title:
--   Is PIsogeny Target Of Point Pair Field Extension
-- statement:
--   Definitions and structural lemmas for Is PIsogeny Target Of Point Pair Field Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPIsogenyTargetOfPointPairFieldExtension.lean

import Mathlib
import Definitions.hex_2d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogTarget
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackBis
import Definitions.hex_90.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyOfFinitePresentationOfIsQProjOver
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeOfIsHeckeWit
import Definitions.hex_4f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPotentialBlockDecomposition
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
noncomputable section
namespace GlobalTheory.UPel.HT.ES.CorrQF
open GlobalTheory.DrinLev.HT.HeckePt GlobalTheory.CechPic
variable {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
end GlobalTheory.UPel.HT.ES.CorrQF


