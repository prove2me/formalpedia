-- Prove2me | solution 1 for Formalism.ELL.IntegerValuedContinuity.continuous_eval
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:18:56.165871+00:00
-- url     : https://prove2.me/submissions/7e82929a-fb4b-447b-b9c0-5b0c46eba270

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
namespace Formalism.ELL.IntegerValuedContinuity
theorem _root_.solution {p : ℕ} [Fact p.Prime] {K : Type*} [NormedField K]
    [NormedAlgebra ℚ_[p] K] (P : Polynomial K) :
    Continuous fun b : ℤ_[p] => P.eval (algebraMap ℚ_[p] K (b : ℚ_[p])) := by
  have h1 : Continuous (algebraMap ℚ_[p] K) := by
    have : (⇑(algebraMap ℚ_[p] K)) = fun c => c • (1 : K) := by
      funext c; exact Algebra.algebraMap_eq_smul_one c
    rw [this]; exact continuous_id.smul continuous_const
  have h2 : Continuous (fun b : ℤ_[p] => (b : ℚ_[p])) := continuous_subtype_val
  exact (P.continuous).comp (h1.comp h2)
end Formalism.ELL.IntegerValuedContinuity
