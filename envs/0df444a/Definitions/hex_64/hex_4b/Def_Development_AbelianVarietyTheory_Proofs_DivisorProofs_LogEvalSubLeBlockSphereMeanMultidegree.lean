-- Prove2me | Definitions.hex_64.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogEvalSubLeBlockSphereMeanMultidegree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogEvalSubLeBlockSphereMeanMultidegree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T18:52:36.125582+00:00
-- url     : https://prove2.me/theorems/644b1d24-8b6b-5adf-9df1-fc696e7fc0b0
-- title:
--   Log Eval Sub Le Block Sphere Mean Multidegree
-- statement:
--   Definitions and structural lemmas for Log Eval Sub Le Block Sphere Mean Multidegree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogEvalSubLeBlockSphereMeanMultidegree.lean

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_83.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockSphereMeanEqOfFrameNormEq
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinSubstLinSubst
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
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
namespace GlobalTheory.LelongBlocksMulti
end GlobalTheory.LelongBlocksMulti


