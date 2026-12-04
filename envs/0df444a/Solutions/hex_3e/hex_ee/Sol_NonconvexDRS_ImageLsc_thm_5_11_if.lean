-- Prove2me | solution 1 for NonconvexDRS.ImageLsc.thm_5_11_if
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:30:48.953444+00:00
-- url     : https://prove2.me/submissions/67365696-7fdf-4628-a50a-8f5ad96e4784

import Mathlib
import Definitions.hex_46.hex_d0.Def_NonconvexDRS_ImageLsc_Setting
import Theorems.hex_ba.hex_44.Thm_NonconvexDRS_ImageLsc_theorem_5_11
namespace NonconvexDRS.ImageLsc

theorem _root_.solution {n p : ℕ} (g : EuclideanSpace ℝ (Fin n) → EReal)
    (hbot : ∀ z, g z ≠ ⊥) (hlsc : LowerSemicontinuous g)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (h55 : ∀ zbar ∈ dom g, Cond55 g B zbar) :
    ∀ sbar ∈ B '' dom g, LowerSemicontinuousAt (NonconvexDRS.ADMM.imageFn B g) sbar := by
  first
  | exact (((NonconvexDRS.ImageLsc.theorem_5_11 g (fun z => (hbot z)) hlsc B)).mpr h55)
  | (intros; exact (((NonconvexDRS.ImageLsc.theorem_5_11 g (fun z => (hbot z)) hlsc B)).mpr h55))
  | (apply NonconvexDRS.ImageLsc.theorem_5_11 <;> first | assumption | infer_instance)

end NonconvexDRS.ImageLsc
