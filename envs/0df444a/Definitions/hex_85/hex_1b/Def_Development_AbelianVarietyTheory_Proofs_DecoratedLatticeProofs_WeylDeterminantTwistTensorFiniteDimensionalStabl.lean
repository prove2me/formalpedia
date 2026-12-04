-- Prove2me | Definitions.hex_85.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylDeterminantTwistTensorFiniteDimensionalStabl
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeylDeterminantTwistTensorFiniteDimensionalStabl
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T15:21:31.525294+00:00
-- url     : https://prove2.me/theorems/851b748f-902c-5119-9b87-e3eaa0388885
-- title:
--   Weyl Determinant Twist Tensor Finite Dimensional Stabl
-- statement:
--   Definitions and structural lemmas for Weyl Determinant Twist Tensor Finite Dimensional Stabl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/WeylDeterminantTwistTensorFiniteDimensionalStabl.lean

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_e9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DelSqIrreducibleUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.KJInf.VnStable
variable {ι : Type} [Fintype ι] {a : ℕ}
end GlobalTheory.KJInf.VnStable


