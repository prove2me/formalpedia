-- Prove2me | solution 1 for GlobalTheory.FlatFibre.riem_flatOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:54:00.829285+00:00
-- url     : https://prove2.me/submissions/3fee96b1-04e6-4e4e-890d-4b36f7df3dd4

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormVerticalNegativeImagPositive

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatFibre
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.FlatFibre
theorem _root_.solution (T : Matrix (Fin g) (Fin g) ℂ) (hT : T.IsSymm) (v w : Fin g → ℂ) :
    riem (flatOf T v) (flatOf T w) = -(herm T v w).im := by
  set Yi := (T.map Complex.im)⁻¹ with hYi
  set X := T.map Complex.re with hX
  have sYi : Yiᵀ = Yi := (hT.map Complex.im).inv
  have sX : Xᵀ = X := hT.map Complex.re
  set a : Fin g → ℝ := fun i => (v i).im
  set b : Fin g → ℝ := fun i => (v i).re
  set a' : Fin g → ℝ := fun i => (w i).im
  set b' : Fin g → ℝ := fun i => (w i).re
  have hr : ∀ (p q p' q' : Fin g → ℝ),
      riem (Sum.elim p q) (Sum.elim p' q') = q ⬝ᵥ p' - p ⬝ᵥ q' := by
    intro p q p' q'
    simp [riem, dotProduct, Finset.sum_sub_distrib]
  have hu_re : ∀ i, ((v ᵥ* Yi.map (fun t : ℝ => (t : ℂ))) i).re = (b ᵥ* Yi) i := by
    intro i
    simp [Matrix.vecMul, dotProduct, Complex.re_sum, b]
  have hu_im : ∀ i, ((v ᵥ* Yi.map (fun t : ℝ => (t : ℂ))) i).im = (a ᵥ* Yi) i := by
    intro i
    simp [Matrix.vecMul, dotProduct, Complex.im_sum, a]
  have hh : (herm T v w).im = (a ᵥ* Yi) ⬝ᵥ b' - (b ᵥ* Yi) ⬝ᵥ a' := by
    simp only [herm, ← hYi]
    simp only [dotProduct, Complex.im_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.star_apply, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, hu_re, hu_im, a', b']
    ring
  have e1 : (b ᵥ* Yi) ⬝ᵥ a' = b ⬝ᵥ (a' ᵥ* Yi) := by
    rw [← dotProduct_mulVec, ← Matrix.vecMul_transpose, sYi]
  have e2 : ((a ᵥ* Yi) ᵥ* X) ⬝ᵥ (a' ᵥ* Yi) = (a ᵥ* Yi) ⬝ᵥ ((a' ᵥ* Yi) ᵥ* X) := by
    rw [← dotProduct_mulVec, ← Matrix.vecMul_transpose, sX]
  show riem (Sum.elim (a ᵥ* Yi) (b - (a ᵥ* Yi) ᵥ* X))
    (Sum.elim (a' ᵥ* Yi) (b' - (a' ᵥ* Yi) ᵥ* X)) = _
  rw [hr, hh, sub_dotProduct, dotProduct_sub, e1, e2, dotProduct_comm b (a' ᵥ* Yi)]
  ring
end GlobalTheory.FlatFibre
