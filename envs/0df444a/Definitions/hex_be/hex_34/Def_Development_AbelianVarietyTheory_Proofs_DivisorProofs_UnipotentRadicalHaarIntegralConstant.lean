-- Prove2me | Definitions.hex_be.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalHaarIntegralConstant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalHaarIntegralConstant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T17:32:41.391416+00:00
-- url     : https://prove2.me/theorems/be348bf3-212c-5c8a-89b9-0c32a33d901f
-- title:
--   Unipotent Radical Haar Integral Constant
-- statement:
--   Definitions and structural lemmas for Unipotent Radical Haar Integral Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalHaarIntegralConstant.lean

import Mathlib
import Definitions.hex_af.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalRationalTranslateStatement
import Definitions.hex_ef.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinTransverseTermFormulaStatement
import Definitions.hex_36.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFunctionCompactRightTranslateStatement
import Definitions.hex_85.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesConvergesRightHalfStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.EisMidConv
end GlobalTheory.EisMidConv


