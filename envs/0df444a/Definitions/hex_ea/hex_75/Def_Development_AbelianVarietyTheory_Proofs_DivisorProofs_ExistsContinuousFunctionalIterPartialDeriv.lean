-- Prove2me | Definitions.hex_ea.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousFunctionalIterPartialDeriv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousFunctionalIterPartialDeriv
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T21:55:08.13184+00:00
-- url     : https://prove2.me/theorems/ea75f5db-b6cd-4c48-838d-515b7c04e494
-- title:
--   Exists Continuous Functional Iter Partial Deriv
-- statement:
--   Definitions and structural lemmas for Exists Continuous Functional Iter Partial Deriv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsContinuousFunctionalIterPartialDeriv.lean

import Mathlib
import Definitions.hex_d8.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZeroMemSolSet
import Definitions.hex_04.hex_05.Def_Formalism_UnipotentAdelicQuotients_EllRegCheck
import Definitions.hex_e1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DwSmoothLocalLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ZetaZeros.D.EllReg GlobalTheory.HCA MeasureTheory Filter Topology
open scoped ContDiff BoundedContinuousFunction
namespace GlobalTheory.HCA
end GlobalTheory.HCA


