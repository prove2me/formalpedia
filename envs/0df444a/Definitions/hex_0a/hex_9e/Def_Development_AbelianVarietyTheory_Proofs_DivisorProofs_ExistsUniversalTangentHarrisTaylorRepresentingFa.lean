-- Prove2me | Definitions.hex_0a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalTangentHarrisTaylorRepresentingFa
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalTangentHarrisTaylorRepresentingFa
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T05:37:58.207921+00:00
-- url     : https://prove2.me/theorems/0a9ec648-7a86-5bc2-93bb-1ae7c30d9474
-- title:
--   Exists Universal Tangent Harris Taylor Representing Fa
-- statement:
--   Definitions and structural lemmas for Exists Universal Tangent Harris Taylor Representing Fa, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniversalTangentHarrisTaylorRepresentingFa.lean

import Mathlib
import Definitions.hex_4b.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRepFam
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectMapsComposeCancel
import Definitions.hex_63.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalFirstOrderDeformationHarrisTaylorStatement
import Definitions.hex_6a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackAlongStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
namespace GlobalTheory.UPel.HT.RepTangent
end GlobalTheory.UPel.HT.RepTangent


