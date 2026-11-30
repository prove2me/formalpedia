-- Prove2me | solution 1 for GlobalTheory.T.second_derivative_holomorphic_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:44:14.586872+00:00
-- url     : https://prove2.me/submissions/1c539a79-77ad-4236-9dea-74b086f4cb17

import Mathlib
import Definitions.hex_80.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondDerivativeHolomorphicSymm
import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_74.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondDerivativeHolomorphicSymmStatement
import Theorems.hex_13.hex_08.Thm_GlobalTheory_fderiv_fderiv_apply_symm_of_eventually_differentiableAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] (φ : E' → E) (b v w : E'), (∀ᶠ c in 𝓝 b, DifferentiableAt ℂ φ c) → fderiv ℂ (fun c => fderiv ℂ φ c v) b w = fderiv ℂ (fun c => fderiv ℂ φ c w) b v := by
  first | exact @GlobalTheory.fderiv_fderiv_apply_symm_of_eventually_differentiableAt | exact GlobalTheory.fderiv_fderiv_apply_symm_of_eventually_differentiableAt | (intros; apply GlobalTheory.fderiv_fderiv_apply_symm_of_eventually_differentiableAt <;> assumption)
end _root_.GlobalTheory.T
