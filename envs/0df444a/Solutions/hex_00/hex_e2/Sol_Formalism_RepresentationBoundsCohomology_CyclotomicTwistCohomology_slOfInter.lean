-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.slOfInter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:35:51.616845+00:00
-- url     : https://prove2.me/submissions/260477cb-c332-4634-a4ef-fd473a2a3b36

import Definitions.hex_92.hex_ed.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForEveryTwist
import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1
import Theorems.hex_16.hex_83.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_mat_cancel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution : StatSLofInter := by
  intro ℓ _ G _ OC _ _ actO r S' Um Y Y' hℓ hU h1
  have cancelY : ∀ A B : Matrix (Fin r) (Fin r) OC, A * Y = B * Y → A = B := by
    intro A B h
    apply mat_cancel (ℓ : OC) hℓ
    have : A * Y * Y' = B * Y * Y' := by rw [h]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_one] at this
    exact this
  constructor
  · apply cancelY
    rw [← hU 1, S'.one, Matrix.mul_one, Matrix.one_mul]
    ext i j
    simp
  · intro g h
    apply cancelY
    rw [← hU (g * h), S'.mul, Matrix.mul_assoc, ← hU g, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.map_mul, ← hU h, Matrix.map_mul]
    congr 2
    ext i j
    simp [map_mul]
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
