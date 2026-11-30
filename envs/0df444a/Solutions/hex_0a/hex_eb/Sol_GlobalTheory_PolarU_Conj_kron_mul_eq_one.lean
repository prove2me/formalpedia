-- Prove2me | solution 1 for GlobalTheory.PolarU.Conj.kron_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:19:42.173916+00:00
-- url     : https://prove2.me/submissions/2eea92df-6405-4449-820a-ace6506a4812

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_15.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarJacobianBlockDiagConjInvariant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU GlobalTheory.PolarU.Conj
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open scoped Kronecker
variable {p q : ℕ}
namespace GlobalTheory.PolarU.Conj
theorem _root_.solution {k k' : Mat p q} (h : k * k' = 1) :
    (k ⊗ₖ k'ᵀ) * (k' ⊗ₖ kᵀ) = 1 := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, h, Matrix.transpose_one,
    Matrix.one_kronecker_one]
end GlobalTheory.PolarU.Conj
