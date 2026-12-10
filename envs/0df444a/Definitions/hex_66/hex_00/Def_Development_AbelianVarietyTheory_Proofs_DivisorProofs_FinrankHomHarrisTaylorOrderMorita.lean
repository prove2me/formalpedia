-- Prove2me | Definitions.hex_66.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankHomHarrisTaylorOrderMorita
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankHomHarrisTaylorOrderMorita
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T08:30:57.829517+00:00
-- url     : https://prove2.me/theorems/6600c69e-3aa2-5577-9701-9585036cd835
-- title:
--   Finrank Hom Harris Taylor Order Morita
-- statement:
--   Definitions and structural lemmas for Finrank Hom Harris Taylor Order Morita, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankHomHarrisTaylorOrderMorita.lean

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_b1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QActMSubAlgebraMap
import Definitions.hex_0a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqMulFinrankMatrixAlgebraHomEqFinrankMulStatement
import Definitions.hex_14.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsActionFactorThroughTensorCharacterStatement
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTensorOrderAlgEquivMatrixCharPStatement
import Definitions.hex_ce.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorTensorOrderAlgEquivMatrixCharZeroStatement
import Definitions.hex_d0.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanOneTmulEqTopAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
namespace GlobalTheory.HTRho
end GlobalTheory.HTRho


