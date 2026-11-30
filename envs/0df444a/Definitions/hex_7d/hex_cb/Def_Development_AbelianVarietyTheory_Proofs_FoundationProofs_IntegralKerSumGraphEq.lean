-- Prove2me | Definitions.hex_7d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralKerSumGraphEq
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralKerSumGraphEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:57:08.56403+00:00
-- url     : https://prove2.me/theorems/7dcb244f-bf22-5400-b5d5-a70e10538e94
-- title:
--   Integral Ker Sum Graph Eq
-- statement:
--   Definitions and structural lemmas for Integral Ker Sum Graph Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralKerSumGraphEq.lean

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_f1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PhDetMulIntegral
import Definitions.hex_94.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeisenbergReproducingKernelSumSpec
import Definitions.hex_bd.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralUnfoldFundamentalDomain
import Definitions.hex_86.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralGaussianUnitaryPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex MeasureTheory GlobalTheory.UnitaryTheta
open scoped BigOperators ComplexConjugate Real Classical
namespace GlobalTheory.UnitaryTheta.Graph
end GlobalTheory.UnitaryTheta.Graph


