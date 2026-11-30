-- Prove2me | solution 1 for GlobalTheory.FiniteLengthCommutant.finiteDimensional_hom_of_simple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:05:32.120918+00:00
-- url     : https://prove2.me/submissions/2211e1ed-aaf0-4e53-8384-76e2ecc37548

import Mathlib
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
import Theorems.hex_e2.hex_b8.Thm_GlobalTheory_FiniteLengthCommutant_finiteDimensional_hom_simple
import Theorems.hex_8c.hex_6f.Thm_GlobalTheory_FiniteLengthCommutant_finiteDimensional_of_exact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteLengthCommutant
variable {R : Type} [Ring R] [Algebra ℂ R]
namespace GlobalTheory.FiniteLengthCommutant
theorem _root_.solution (M : Type) [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    [IsSimpleModule R M] (hM : Module.rank ℂ M ≤ Cardinal.aleph0)
    (N : Type) [AddCommGroup N] [Module R N] (hN : IsFiniteLength R N) :
    ∀ [Module ℂ N] [IsScalarTower ℂ R N], FiniteDimensional ℂ (M →ₗ[R] N) := by
  induction hN with
  | of_subsingleton => intro _ _; infer_instance
  | @of_simple_quotient N _ _ P _ _ ih =>
    intro _ _
    haveI := ih
    haveI := finiteDimensional_hom_simple (R := R) M (N ⧸ P) hM
    refine finiteDimensional_of_exact (A := M →ₗ[R] P) (C := M →ₗ[R] N ⧸ P)
      (LinearMap.compRight ℂ P.subtype) (LinearMap.compRight ℂ P.mkQ) ?_
    intro b hb
    refine ⟨b.codRestrict P fun x => ?_, by ext x; rfl⟩
    have := congrArg (fun u : M →ₗ[R] N ⧸ P => u x) hb
    simpa using this
end GlobalTheory.FiniteLengthCommutant
