-- Prove2me | solution 3 for Formalism.ELL.IntegerValuedContinuity.continuous_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:16:32.905752+00:00
-- url     : https://prove2.me/submissions/e7ac9161-0596-4629-af51-747156773514

import Definitions.hex_b6.hex_ff.Def_Formalism_EllipticTorsion_Statement
import Definitions.hex_aa.hex_31.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_IntVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ELL Formalism.ELL.IntegerValuedContinuity
theorem solution {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (P : Polynomial K) :
    Continuous fun b : ℤ_[p] => P.eval (algebraMap ℚ_[p] K (b : ℚ_[p])) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
