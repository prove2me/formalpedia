-- Prove2me | Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
-- name    : CVQKD_Components_CovarianceAlgebra
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:28:16.160383+00:00
-- url     : https://prove2.me/theorems/e2b4df66-c99c-5ac3-9a76-2a7d6da9888f
-- title:
--   CVQKD definitions for Components / CovarianceAlgebra
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Components.CovarianceAlgebra` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Exact finite parameter algebra under the original matrix-ball premise. These results do not identify the matrix entries with actual heterodyne moments or assert any thermal spectral classification. Specifically, it provides `aliceVariance_one_le`, `bobVariance_one_le`, `crossCovariance_eq_mul_right`, `leftCovariance_posDef`, `leftCovariance_sub_one`, `recordedCorrelation_sq_le_alice_excess`, `recordedCorrelation_sq_le_bob_excess`, `rightCovariance_posDef`, `rightCovariance_sub_one`, `rightDefect_posDef`, and 3 further auxiliary declarations (13 declarations in total).
--
--   Mathematically, these definitions belong to the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.CovarianceAlgebra` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/CovarianceAlgebra.lean#L13-L153

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

/-! Exact finite parameter algebra under the original matrix-ball premise.
These results do not identify the matrix entries with actual heterodyne moments
or assert any thermal spectral classification. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
open Matrix
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Resolution

/-- The original left defect condition also gives the right defect condition.
No invertibility of the parameter matrix is required. -/
theorem rightDefect_posDef (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    (1 - Λ.conjTranspose * Λ).PosDef := by
  have h := (conjTranspose_mem_matrixBall_iff Λ).mpr hΛ
  simpa only [matrixBall, Set.mem_ofPred_eq, conjTranspose_conjTranspose] using h

theorem leftCovariance_posDef (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    (leftCovariance Λ).PosDef := hΛ.inv

theorem rightCovariance_posDef (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    (rightCovariance Λ).PosDef := (rightDefect_posDef Λ hΛ).inv

/-- The two resolvents intertwine with the original, possibly singular parameter. -/
theorem crossCovariance_eq_mul_right (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    crossCovariance Λ = Λ * rightCovariance Λ := by
  let := hΛ.isUnit.invertible
  let := (rightDefect_posDef Λ hΛ).isUnit.invertible
  unfold crossCovariance leftCovariance rightCovariance
  rw [Matrix.inv_mul_eq_iff_eq_mul_of_invertible]
  have hi : (1 - Λ * Λ.conjTranspose) * Λ =
      Λ * (1 - Λ.conjTranspose * Λ) := by noncomm_ring
  rw [← mul_assoc, hi, mul_assoc, Matrix.mul_inv_of_invertible, mul_one]

/-- The left resolvent excess is a positive Gram-type product. -/
theorem leftCovariance_sub_one (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    leftCovariance Λ - 1 = Λ * rightCovariance Λ * Λ.conjTranspose := by
  let := hΛ.isUnit.invertible
  have hi : leftCovariance Λ - leftCovariance Λ * Λ * Λ.conjTranspose = 1 := by
    have hi := Matrix.inv_mul_of_invertible (1 - Λ * Λ.conjTranspose)
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc] at hi
    exact hi
  have he : leftCovariance Λ - 1 = leftCovariance Λ * Λ * Λ.conjTranspose := by
    apply sub_eq_iff_eq_add.mpr
    simpa only [add_comm] using sub_eq_iff_eq_add.mp hi
  rw [he, show leftCovariance Λ * Λ = Λ * rightCovariance Λ from
    crossCovariance_eq_mul_right Λ hΛ]

/-- The right resolvent excess is the dual positive Gram-type product. -/
theorem rightCovariance_sub_one (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    rightCovariance Λ - 1 = Λ.conjTranspose * leftCovariance Λ * Λ := by
  have h := leftCovariance_sub_one Λ.conjTranspose (by simpa only [conjTranspose_conjTranspose] using rightDefect_posDef Λ hΛ)
  simpa only [leftCovariance, rightCovariance, conjTranspose_conjTranspose] using h

theorem aliceVariance_one_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    1 ≤ aliceVariance Λ := by
  have hp := (rightCovariance_posDef Λ hΛ).posSemidef.mul_mul_conjTranspose_same Λ
  rw [← leftCovariance_sub_one Λ hΛ] at hp
  have h := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := 0))).1
  simpa only [aliceVariance, Matrix.sub_apply, Complex.sub_re, one_apply_eq,
    Complex.one_re, sub_nonneg] using h

theorem bobVariance_one_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    1 ≤ bobVariance Λ := by
  have hp := (leftCovariance_posDef Λ hΛ).posSemidef.conjTranspose_mul_mul_same Λ
  rw [← rightCovariance_sub_one Λ hΛ] at hp
  have h := (Complex.nonneg_iff.mp (hp.diag_nonneg (i := 0))).1
  simpa only [bobVariance, Matrix.sub_apply, Complex.sub_re, one_apply_eq,
    Complex.one_re, sub_nonneg] using h

 theorem re_mul_conj (z : ℂ) : (z * conj z).re = ‖z‖ ^ 2 := by
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

 theorem re_conj_mul (z : ℂ) : (conj z * z).re = ‖z‖ ^ 2 := by
  rw [mul_comm, re_mul_conj]

/-- Entrywise Cauchy--Schwarz, stated with the two exact Gram diagonals. -/
 theorem norm_mul_entry_sq_le (A B : ParameterMatrix) (i j : Fin 2) :
    ‖(A * B) i j‖ ^ 2 ≤ ((A * A.conjTranspose) i i).re *
      ((B.conjTranspose * B) j j).re := by
  have hnorm : ‖(A * B) i j‖ ≤ ∑ k, ‖A i k‖ * ‖B k j‖ := by
    simpa only [Matrix.mul_apply, norm_mul] using
      norm_sum_le Finset.univ (fun k => A i k * B k j)
  have hleft : ((A * A.conjTranspose) i i).re = ∑ k, ‖A i k‖ ^ 2 := by
    simp only [Matrix.mul_apply, Complex.re_sum, conjTranspose_apply, Complex.star_def,
      re_mul_conj]
  have hright : ((B.conjTranspose * B) j j).re = ∑ k, ‖B k j‖ ^ 2 := by
    simp only [Matrix.mul_apply, Complex.re_sum, conjTranspose_apply, Complex.star_def,
      re_conj_mul]
  rw [hleft, hright]
  calc
    ‖(A * B) i j‖ ^ 2 ≤ (∑ k, ‖A i k‖ * ‖B k j‖) ^ 2 := by gcongr
    _ ≤ (∑ k, ‖A i k‖ ^ 2) * (∑ k, ‖B k j‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _

/-- The first squared-correlation bound. Its proof has no divisions by a
variance excess or by the correlation, and therefore includes their zero cases. -/
theorem recordedCorrelation_sq_le_alice_excess (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    ‖recordedCorrelation Λ‖ ^ 2 ≤ (aliceVariance Λ - 1) * bobVariance Λ := by
  let S := CFC.sqrt (rightCovariance Λ)
  have hS : S.conjTranspose = S :=
    (CFC.sqrt_nonneg (rightCovariance Λ)).posSemidef.isHermitian.eq
  have hsq : S * S = rightCovariance Λ :=
    CFC.sqrt_mul_sqrt_self _ (rightCovariance_posDef Λ hΛ).posSemidef.nonneg
  have hcross : (Λ * S) * S = crossCovariance Λ := by
    rw [mul_assoc, hsq, crossCovariance_eq_mul_right Λ hΛ]
  have hleft : (Λ * S) * (Λ * S).conjTranspose = leftCovariance Λ - 1 := by
    calc
      (Λ * S) * (Λ * S).conjTranspose = (Λ * S) * (S * Λ.conjTranspose) := by
        rw [conjTranspose_mul, hS]
      _ = Λ * (S * S) * Λ.conjTranspose := by noncomm_ring
      _ = leftCovariance Λ - 1 := by rw [hsq, leftCovariance_sub_one Λ hΛ]
  have hright : S.conjTranspose * S = rightCovariance Λ := by rw [hS, hsq]
  have h := norm_mul_entry_sq_le (Λ * S) S 0 0
  rw [hcross, hleft, hright] at h
  simpa only [recordedCorrelation, Complex.norm_conj, aliceVariance, bobVariance,
    Matrix.sub_apply, one_apply_eq, Complex.sub_re, Complex.one_re] using h

/-- The dual squared-correlation bound, including singular parameters and
zero correlation under the sole original matrix-ball premise. -/
theorem recordedCorrelation_sq_le_bob_excess (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    ‖recordedCorrelation Λ‖ ^ 2 ≤ aliceVariance Λ * (bobVariance Λ - 1) := by
  let S := CFC.sqrt (leftCovariance Λ)
  have hS : S.conjTranspose = S :=
    (CFC.sqrt_nonneg (leftCovariance Λ)).posSemidef.isHermitian.eq
  have hsq : S * S = leftCovariance Λ :=
    CFC.sqrt_mul_sqrt_self _ (leftCovariance_posDef Λ hΛ).posSemidef.nonneg
  have hcross : S * (S * Λ) = crossCovariance Λ := by
    rw [← mul_assoc, hsq]
    rfl
  have hleft : S * S.conjTranspose = leftCovariance Λ := by rw [hS, hsq]
  have hright : (S * Λ).conjTranspose * (S * Λ) = rightCovariance Λ - 1 := by
    calc
      (S * Λ).conjTranspose * (S * Λ) = (Λ.conjTranspose * S) * (S * Λ) := by
        rw [conjTranspose_mul, hS]
      _ = Λ.conjTranspose * (S * S) * Λ := by noncomm_ring
      _ = rightCovariance Λ - 1 := by rw [hsq, rightCovariance_sub_one Λ hΛ]
  have h := norm_mul_entry_sq_le S (S * Λ) 0 0
  rw [hcross, hleft, hright] at h
  simpa only [recordedCorrelation, Complex.norm_conj, aliceVariance, bobVariance,
    Matrix.sub_apply, one_apply_eq, Complex.sub_re, Complex.one_re] using h

end CVQKD.Components


