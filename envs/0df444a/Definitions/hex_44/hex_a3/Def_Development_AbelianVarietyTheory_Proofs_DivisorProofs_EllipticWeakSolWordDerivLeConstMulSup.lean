-- Prove2me | Definitions.hex_44.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticWeakSolWordDerivLeConstMulSup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticWeakSolWordDerivLeConstMulSup
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T22:07:22.050794+00:00
-- url     : https://prove2.me/theorems/44a3e5f1-04d1-4715-aec3-5014e972e0ce
-- title:
--   Elliptic Weak Sol Word Deriv Le Const Mul Sup
-- statement:
--   Definitions and structural lemmas for Elliptic Weak Sol Word Deriv Le Const Mul Sup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EllipticWeakSolWordDerivLeConstMulSup.lean

import Mathlib
import Definitions.hex_d8.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZeroMemSolSet
import Definitions.hex_04.hex_05.Def_Formalism_UnipotentAdelicQuotients_EllRegCheck
import Definitions.hex_e1.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DwSmoothLocalLinear
import Definitions.hex_b6.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AestronglyMeasurableExtendByZeroOffSubset
import Definitions.hex_cf.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EllipticSystemDerivativeContinuousFunctionalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ZetaZeros.D.EllReg GlobalTheory.HCA MeasureTheory
open scoped ContDiff BoundedContinuousFunction
noncomputable section
namespace GlobalTheory.HCA.SupEst
variable {d : ℕ}
end GlobalTheory.HCA.SupEst
end


