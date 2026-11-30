-- Prove2me | Definitions.hex_b6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralGaussianUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralGaussianUnitary
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:20:01.875521+00:00
-- url     : https://prove2.me/theorems/b6c8420d-e724-5cf0-b547-7cc5f14f362d
-- title:
--   Integral Gaussian Unitary
-- statement:
--   Definitions and structural lemmas for Integral Gaussian Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralGaussianUnitary.lean

import Mathlib
import Definitions.hex_08.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsPosHermFormV
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_52.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrthonormalBasisEigenOfInnerMap
import Definitions.hex_77.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralCexpGaussianPlaneStatement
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
namespace GlobalTheory.UnitaryTheta
end GlobalTheory.UnitaryTheta


