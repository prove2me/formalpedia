-- Prove2me | Definitions.hex_38.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimension
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T05:43:32.600681+00:00
-- url     : https://prove2.me/theorems/3880620f-3bee-5d98-a242-c98fd08133de
-- title:
--   Smooth Of Relative Dimension
-- statement:
--   Definitions and structural lemmas for Smooth Of Relative Dimension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOfRelativeDimension.lean

import Mathlib
import Definitions.hex_4b.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRepFam
import Definitions.hex_35.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorFormallySmoothSquareZeroLiftStatement
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfArtinianSquareZeroLiftingNoetherianBaseStatement
import Definitions.hex_3f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfRelativeDimensionOfUniversalFirstOrderTaStatement
import Definitions.hex_77.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectPullbackCompStatement
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_cf.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackStatement
import Definitions.hex_71.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalTangentHarrisTaylorRepresentingFaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
namespace GlobalTheory.UPel.HT
end GlobalTheory.UPel.HT


