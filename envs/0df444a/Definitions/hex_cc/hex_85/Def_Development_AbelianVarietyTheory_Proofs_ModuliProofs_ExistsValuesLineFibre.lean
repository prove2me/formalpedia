-- Prove2me | Definitions.hex_cc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsValuesLineFibre
-- name    : Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsValuesLineFibre
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:41:26.774268+00:00
-- url     : https://prove2.me/theorems/cc858e46-fc23-4f98-b559-e86a388a1dce
-- title:
--   Exists Values Line Fibre
-- statement:
--   Definitions and structural lemmas for Exists Values Line Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsValuesLineFibre.lean

import Mathlib
import Definitions.hex_66.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HZeroPullbackFieldConstant
import Definitions.hex_68.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsBasisOfIsField
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open scoped Matrix Topology
namespace GlobalTheory.ThetaFamily
end GlobalTheory.ThetaFamily


