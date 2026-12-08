-- Prove2me | solution 3 for GlobalTheory.HermForm.mem_unitaryGroup
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:30:28.575487+00:00
-- url     : https://prove2.me/submissions/2b9ad225-ee10-4d5b-b029-53bda2c1d41f

import Mathlib
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField
open GlobalTheory
open GlobalTheory.HermForm
variable {R M N P : Type*} [CommRing R] [StarRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
variable (h : HermForm R M)
variable {h}
theorem solution {g : M ≃ₗ[R] M} :
    g ∈ h.unitaryGroup ↔ ∀ x y, h (g x) (g y) = h x y := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold h.unitaryGroup; first | tauto | simp_all | grind | aesop)
