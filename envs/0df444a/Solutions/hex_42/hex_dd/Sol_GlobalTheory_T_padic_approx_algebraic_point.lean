-- Prove2me | solution 1 for GlobalTheory.T.padic_approx_algebraic_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:59.841112+00:00
-- url     : https://prove2.me/submissions/50c7ed1f-0c88-46b6-b60a-3fd90e9608df

import Mathlib
import Definitions.hex_23.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicApproxAlgebraicPoint
import Mathlib
import Definitions.hex_89.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicApproxAlgebraicPointStatement
import Theorems.hex_6c.hex_06.Thm_GlobalTheory_AlgPointsDense_exists_algebraic_approx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (R : Type) [CommRing R] [Algebra K R] [Algebra.FiniteType K R] (p : ℕ) [Fact p.Prime] (ε : R →+* ℂ_[p]) (s : Finset R) (η : ℝ), 0 < η → ∃ (ι : AlgebraicClosure K →+* ℂ_[p]) (φ : R →ₐ[K] AlgebraicClosure K), ∀ h ∈ s, ‖ι (φ h) - ε h‖ < η := by
  first | exact @GlobalTheory.AlgPointsDense.exists_algebraic_approx | exact GlobalTheory.AlgPointsDense.exists_algebraic_approx | (intros; apply GlobalTheory.AlgPointsDense.exists_algebraic_approx <;> assumption)
end _root_.GlobalTheory.T
