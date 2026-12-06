-- Prove2me | Definitions.hex_91.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPairFlagsDifferingOneStep
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericPairFlagsDifferingOneStep
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T18:55:24.841772+00:00
-- url     : https://prove2.me/theorems/914861b8-45c0-5dd9-ac01-3fe0e84d3168
-- title:
--   Exists Generic Pair Flags Differing One Step
-- statement:
--   Definitions and structural lemmas for Exists Generic Pair Flags Differing One Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGenericPairFlagsDifferingOneStep.lean

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsValuationSubringRatFuncXResidueZeroStatement
import Definitions.hex_ac.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftValuativeCriterionVarietiesStatement
import Definitions.hex_07.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShearedGenericFlagEqGenericFlagAtSpecialStatement
import Definitions.hex_fd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagOfDominantPointAsTriangularMatrixStatement
import Definitions.hex_1a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixElementaryShearPropertiesStatement
import Definitions.hex_e4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagCommonClosedPointOfGeneric
import Definitions.hex_bc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgHomFunctionFieldOfSpecializesGenericPoi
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
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
namespace GlobalTheory.FlagPush.Gen
end GlobalTheory.FlagPush.Gen


