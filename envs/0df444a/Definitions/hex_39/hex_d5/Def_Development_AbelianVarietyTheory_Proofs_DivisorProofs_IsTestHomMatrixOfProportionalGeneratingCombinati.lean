-- Prove2me | Definitions.hex_39.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTestHomMatrixOfProportionalGeneratingCombinati
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTestHomMatrixOfProportionalGeneratingCombinati
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:35:05.996658+00:00
-- url     : https://prove2.me/theorems/39d5f0e5-d75c-5a1f-9c83-f4153b782f85
-- title:
--   Is Test Hom Matrix Of Proportional Generating Combinati
-- statement:
--   Definitions and structural lemmas for Is Test Hom Matrix Of Proportional Generating Combinati, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTestHomMatrixOfProportionalGeneratingCombinati.lean

import Mathlib
import Definitions.hex_c8.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordComp
import Definitions.hex_b7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsGeneratorIsoBundleOfMatrixRelationStatement
import Definitions.hex_12.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoNormalisationAtZeroSectionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat GlobalTheory.HomFixUniv
noncomputable section
namespace GlobalTheory.HomFixCond
end GlobalTheory.HomFixCond


