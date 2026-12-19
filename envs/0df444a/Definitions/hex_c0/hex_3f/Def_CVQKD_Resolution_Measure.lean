-- Prove2me | Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
-- name    : CVQKD_Resolution_Measure
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:09:45.213144+00:00
-- url     : https://prove2.me/theorems/c03f4b86-58ae-5c86-945a-daf1d5da4aa8
-- title:
--   CVQKD definitions for Resolution / Measure
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Resolution.Measure` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `continuous_normalizingDeterminant`, `instBorelSpaceParameterMatrix`, `instMeasureSpaceParameterMatrix`, `isOpen_matrixBall`, `manuscriptMeasure`, `matrixBall_eq_trace_det`, `measurableSet_matrixBall`, `normalizingDeterminant_eq_re_det`, `normalizingDeterminant_le_one`, `normalizingDeterminant_pos_of_mem`, and 2 further auxiliary declarations (12 declarations in total).
--
--   Mathematically, these definitions belong to the phase-space resolution of the identity and coherent-state integration formulas layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Resolution.Measure` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/Measure.lean#L16-L85

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.Matrix

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexOrder Matrix.Norms.Elementwise
open MeasureTheory Matrix Set
namespace CVQKD.Resolution
open CVQKD.Fock

scoped instance : MeasureSpace ParameterMatrix :=
  inferInstanceAs (MeasureSpace (Fin 2 → Fin 2 → ℂ))
open scoped CVQKD.Resolution
scoped instance : BorelSpace ParameterMatrix :=
  inferInstanceAs (BorelSpace (Fin 2 → Fin 2 → ℂ))
scoped instance parameterMatrixFiniteMeasureOnCompacts : IsFiniteMeasureOnCompacts (volume : Measure ParameterMatrix) :=
  inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure (Fin 2 → Fin 2 → ℂ)))

/-- The literal invariant measure, with ordinary real/imaginary volume on each entry. -/
def manuscriptMeasure (n : ℕ) : Measure ParameterMatrix :=
  ((volume : Measure ParameterMatrix).restrict matrixBall).withDensity
    (fun A => ENNReal.ofReal
      (CVQKD.Gaussian.aN n / Real.pi ^ 4 * (normalizingDeterminant A)⁻¹ ^ 4))

/-- The determinant definition via the actual spectrum equals the coordinate polynomial. -/
theorem normalizingDeterminant_eq_re_det (A : ParameterMatrix) :
    normalizingDeterminant A = (1 - A * A.conjTranspose).det.re := by
  rw [det_one_sub_self_mul_conjTranspose, Complex.ofReal_re]
  rfl

@[fun_prop] theorem continuous_normalizingDeterminant : Continuous normalizingDeterminant := by
  change Continuous (fun A : ParameterMatrix => normalizingDeterminant A)
  simp_rw [normalizingDeterminant_eq_re_det]
  exact Complex.continuous_re.comp (continuous_const.sub (continuous_id.matrix_mul
    continuous_id.matrix_conjTranspose)).matrix_det

 theorem posDef_two_iff_trace_det {A : ParameterMatrix} (hA : A.IsHermitian) :
    A.PosDef ↔ 0 < A.trace.re ∧ 0 < A.det.re := by
  have ht : A.trace.re = hA.eigenvalues 0 + hA.eigenvalues 1 := by
    rw [hA.trace_eq_sum_eigenvalues, Fin.sum_univ_two]
    simp
  have hd : A.det.re = hA.eigenvalues 0 * hA.eigenvalues 1 := by
    rw [hA.det_eq_prod_eigenvalues, Fin.prod_univ_two]
    norm_cast
  rw [hA.posDef_iff_eigenvalues_pos, ht, hd]
  constructor
  · intro h
    exact ⟨add_pos (h 0) (h 1), mul_pos (h 0) (h 1)⟩
  · rintro ⟨hs, hp⟩ i
    have h0 : 0 < hA.eigenvalues 0 := by nlinarith
    have h1 : 0 < hA.eigenvalues 1 := by nlinarith
    fin_cases i <;> assumption

theorem matrixBall_eq_trace_det : matrixBall =
    {A : ParameterMatrix | 0 < (1 - A * A.conjTranspose).trace.re ∧
      0 < normalizingDeterminant A} := by
  ext A
  change (1 - A * A.conjTranspose).PosDef ↔
    0 < (1 - A * A.conjTranspose).trace.re ∧ 0 < normalizingDeterminant A
  rw [normalizingDeterminant_eq_re_det,
    posDef_two_iff_trace_det (Matrix.isHermitian_one.sub
      (Matrix.isHermitian_mul_conjTranspose_self A))]

theorem isOpen_matrixBall : IsOpen matrixBall := by
  rw [matrixBall_eq_trace_det]
  apply IsOpen.inter
  · exact isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.sub
      (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)).matrix_trace)
  · exact isOpen_lt continuous_const continuous_normalizingDeterminant

theorem measurableSet_matrixBall : MeasurableSet matrixBall := isOpen_matrixBall.measurableSet

theorem normalizingDeterminant_pos_of_mem {A : ParameterMatrix} (hA : A ∈ matrixBall) :
    0 < normalizingDeterminant A := normalizingDeterminant_pos A hA

theorem normalizingDeterminant_le_one {A : ParameterMatrix} (hA : A ∈ matrixBall) :
    normalizingDeterminant A ≤ 1 := by
  rcases singularSquares_mem_Ico A hA with ⟨⟨hx0,hx1⟩,⟨hy0,hy1⟩⟩
  unfold normalizingDeterminant
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hy1.le)]

end CVQKD.Resolution


