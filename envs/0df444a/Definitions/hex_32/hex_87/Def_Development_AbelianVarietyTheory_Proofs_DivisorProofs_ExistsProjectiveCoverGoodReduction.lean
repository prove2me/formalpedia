-- Prove2me | Definitions.hex_32.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjectiveCoverGoodReduction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjectiveCoverGoodReduction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:49:58.807667+00:00
-- url     : https://prove2.me/theorems/3287e96b-b8a5-58e0-8182-47e0d7c81382
-- title:
--   Exists Projective Cover Good Reduction
-- statement:
--   Definitions and structural lemmas for Exists Projective Cover Good Reduction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsProjectiveCoverGoodReduction.lean

import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_25.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriFrames
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTriangularFramesGoodPrimes
import Definitions.hex_d1.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularFramesOnSmoothCurvesStatement
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.FlagLines
end GlobalTheory.FlagLines


