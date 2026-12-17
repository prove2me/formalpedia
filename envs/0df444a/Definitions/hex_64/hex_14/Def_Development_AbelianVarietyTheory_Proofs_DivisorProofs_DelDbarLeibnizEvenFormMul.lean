-- Prove2me | Definitions.hex_64.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarLeibnizEvenFormMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarLeibnizEvenFormMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:02:53.28479+00:00
-- url     : https://prove2.me/theorems/64145b83-4ad2-57c3-96f2-dfd9de389755
-- title:
--   Del Dbar Leibniz Even Form Mul
-- statement:
--   Definitions and structural lemmas for Del Dbar Leibniz Even Form Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelDbarLeibnizEvenFormMul.lean

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_3f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnCoefficientsComplexFormMulStatement
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocalStatement
import Definitions.hex_f2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLeibnizOfCommuteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff ComplexConjugate Topology
namespace GlobalTheory.CxForm.HolAtlas
end GlobalTheory.CxForm.HolAtlas


