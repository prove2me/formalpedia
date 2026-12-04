-- Prove2me | solution 1 for GlobalTheory.HWL.MatDecompl.isUnit_of_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:06:48.855679+00:00
-- url     : https://prove2.me/submissions/34eaeb84-cb36-4481-bcd8-7531b5e0ff8b

import Mathlib
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Definitions.hex_ee.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SeriesOfPrecomplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Decompl GlobalTheory.FrobDescent
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.MatDecompl
variable {E A R : Type} [CommRing E] [CommRing A] [CommRing R] {n : Type} [Fintype n]
  [DecidableEq n] {ι : A →+* R} {p : ℕ} {t : R}
namespace GlobalTheory.HWL.MatDecompl
theorem _root_.solution (hJ : ∀ x : R, IsUnit (1 + (p : R) * x)) {X Y r : Matrix n n R}
    (h : X * Y = 1 + (p : R) • r) : IsUnit X := by
  rw [Matrix.isUnit_iff_isUnit_det]
  refine isUnit_of_mul_isUnit_left (y := Y.det) ?_
  rw [← Matrix.det_mul, h, Matrix.det_one_add_smul, add_assoc, pow_two, ← mul_assoc, ← add_mul,
    mul_comm]
  exact hJ _
end GlobalTheory.HWL.MatDecompl
