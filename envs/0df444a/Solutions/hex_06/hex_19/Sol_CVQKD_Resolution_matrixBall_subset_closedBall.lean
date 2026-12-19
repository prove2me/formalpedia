-- Prove2me | solution 1 for CVQKD.Resolution.matrixBall_subset_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:35.471937+00:00
-- url     : https://prove2.me/submissions/bfcd45aa-38a6-4cf1-802a-b61b53f752e3

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
namespace CVQKD.Resolution
open CVQKD.Fock

open scoped CVQKD.Resolution

/-- Entrywise strict bounds follow from the actual positive-definite Gram defect. -/
private theorem norm_entry_lt_one {A : ParameterMatrix} (hA : A ∈ matrixBall) (i j : Fin 2) :
    ‖A i j‖ < 1 := by
  have h := (hA.diag_pos (i := i))
  have hr := (Complex.pos_iff.mp h).1
  have hs : 0 < 1 - (‖A i 0‖ ^ 2 + ‖A i 1‖ ^ 2) := by
    simpa [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_pow, Complex.ofReal_re] using hr
  fin_cases j
  · change ‖A i 0‖ < 1
    nlinarith [norm_nonneg (A i 0), sq_nonneg ‖A i 1‖]
  · change ‖A i 1‖ < 1
    nlinarith [norm_nonneg (A i 1), sq_nonneg ‖A i 0‖]
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock
open scoped CVQKD.Resolution

theorem solution : matrixBall ⊆ Metric.closedBall (0 : ParameterMatrix) 1 := by
  intro A hA
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (Matrix.norm_le_iff (by norm_num)).mpr
  intro i j
  exact (norm_entry_lt_one hA i j).le
