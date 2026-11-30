-- Prove2me | solution 1 for GlobalTheory.isoTransvection.isometry
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T15:54:27.071164+00:00
-- url     : https://prove2.me/submissions/aa7874ec-46b7-400c-9942-3fa9cd22345d

import Mathlib
import Definitions.hex_14.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_DifferentiableToContinuousLinearMap
import Theorems.hex_3e.hex_69.Thm_GlobalTheory_isoTransvection_form_apply_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Module
variable {R M : Type*} [CommRing R] [StarRing R] [AddCommGroup M] [Module R M]
open GlobalTheory.isoTransvection
variable (h : M →ₗ[R] M →ₗ⋆[R] R) (x : M) (hx : h x x = 0)
variable {h}
namespace GlobalTheory.isoTransvection
theorem _root_.solution (hh : ∀ u v, h v u = star (h u v)) {b : R} (hb : b + star b = 0) (u v : M) :
    h (isoTransvection h x hx b u) (isoTransvection h x hx b v) = h u v := by
  rw [form_apply_apply x hx hh, hb]; simp
end GlobalTheory.isoTransvection
