-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.mat_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:22.301347+00:00
-- url     : https://prove2.me/submissions/34c54597-1e37-4987-b0f9-06a98664d52e

import Definitions.hex_92.hex_ed.Def_Formalism_WachLatticeTwists_SandwichH1Classes_PerturbationForEveryTwist
import Definitions.hex_c1.hex_0e.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_SandwichCompositeOnH1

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
theorem _root_.solution {OC : Type} [CommRing OC] {r : ℕ} (t : OC) (ht : ∀ a : OC, t * a = 0 → a = 0)
    {A B : Matrix (Fin r) (Fin r) OC} (h : t • A = t • B) : A = B := by
  ext i j
  have := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  have h2 : t * (A i j - B i j) = 0 := by rw [mul_sub, this, sub_self]
  exact sub_eq_zero.mp (ht _ h2)
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
