-- Prove2me | solution 1 for GlobalTheory.Forms.exists_balForms_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:15:59.715057+00:00
-- url     : https://prove2.me/submissions/5f751cd3-e916-4355-9851-5eb73d6bb254

import Mathlib
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Theorems.hex_1e.hex_7f.Thm_GlobalTheory_Forms_exists_balForms_lift
import Theorems.hex_c0.hex_3f.Thm_GlobalTheory_Forms_coe_expTwoPiI
import Theorems.hex_ed.hex_fd.Thm_GlobalTheory_Forms_expTwoPiI_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {O : Type*} [CommRing O] [StarRing O] {X : Type*} [AddCommGroup X] [Module O X]
namespace GlobalTheory.Forms
theorem _root_.solution {w : O} (hw : w + star w = 1) [Module.Finite O X]
    [Module.Projective O X] [Module.Free ℤ O] {τ : Bil X (Additive ℂˣ)}
    (hτ : τ ∈ balForms ℤ O X (Additive ℂˣ)) :
    ∃ T ∈ balForms ℤ O X ℂ,
      ∀ y x, ((τ y x).toMul : ℂ) = Complex.exp (2 * Real.pi * Complex.I * T y x) := by
  obtain ⟨T, hT, h⟩ := exists_balForms_lift hw expTwoPiI expTwoPiI_surjective hτ
  exact ⟨T, hT, fun y x => by rw [← h, coe_expTwoPiI]⟩
end GlobalTheory.Forms
