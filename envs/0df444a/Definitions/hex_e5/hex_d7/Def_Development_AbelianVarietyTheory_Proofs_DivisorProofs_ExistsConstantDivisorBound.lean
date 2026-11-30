-- Prove2me | Definitions.hex_e5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantDivisorBound
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T10:08:12.893861+00:00
-- url     : https://prove2.me/theorems/e5d7ffa2-fb48-5f83-84d6-af7749b904cb
-- title:
--   Exists Constant Divisor Bound
-- statement:
--   Definitions and structural lemmas for Exists Constant Divisor Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantDivisorBound.lean

import Mathlib
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_79.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBoundStatement
import Definitions.hex_0b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSqPrimesTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.WeightThresholdDefs
namespace GlobalTheory.TailBound
section Kap
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
end Kap
open Classical
section Shim
variable {D : D7} (Y : ShimX D.what₂.Tau)
end Shim
end GlobalTheory.TailBound


