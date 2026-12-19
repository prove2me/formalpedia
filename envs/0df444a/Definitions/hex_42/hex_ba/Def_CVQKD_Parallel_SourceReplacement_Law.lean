-- Prove2me | Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
-- name    : CVQKD_Parallel_SourceReplacement_Law
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:23:27.092817+00:00
-- url     : https://prove2.me/theorems/42ba09f5-ec79-5671-9be4-a1a936b963a3
-- title:
--   CVQKD definitions for Parallel / SourceReplacement / Law
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.SourceReplacement.Law` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Exact ordinary-volume record law and its real change of variables to the manuscript's normalized Gaussian modulation law. Specifically, it provides `aliceDensity`, `aliceDensity_eq`, `aliceDensity_eq_gaussian`, `aliceLaw`, `aliceLaw_eq_gaussian`, `aliceLaw_probability`, `conditionalScalar_sq`, `conjugationIsometry`, `gaussianLaw`, `gaussianLaw_probability`, and 1 further auxiliary declarations (11 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.SourceReplacement.Law` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/SourceReplacement/Law.lean#L31-L139

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Exact ordinary-volume record law and its real change of variables to the
manuscript's normalized Gaussian modulation law. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open MeasureTheory
namespace CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem conditionalScalar_sq (n : ℕ) (p : Parameter) (x : Outcome n) :
    conditionalScalar n p x ^ 2 =
      (1 - p.val ^ 2) ^ n * Real.exp (-(1 - p.val ^ 2) * ‖x‖ ^ 2) := by
  unfold conditionalScalar
  rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt p.gap_pos.le,
    ← Real.exp_nat_mul]
  congr 2
  ring

/-- Actual Alice POVM density relative to ordinary complex Lebesgue volume. -/
def aliceDensity (n : ℕ) (p : Parameter) (x : Outcome n) : ℝ :=
  (Real.pi ^ n)⁻¹ * ‖eveBra (opticalCoherent x) (source n p)‖ ^ 2

theorem aliceDensity_eq (n : ℕ) (p : Parameter) (x : Outcome n) :
    aliceDensity n p x = ((1 - p.val ^ 2) / Real.pi) ^ n *
      Real.exp (-(1 - p.val ^ 2) * ‖x‖ ^ 2) := by
  rw [aliceDensity, aliceBra_source, norm_smul, opticalCoherent_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, conditionalScalar_sq, div_pow]
  ring

theorem aliceDensity_eq_gaussian (n : ℕ) (p : Parameter) (x : Outcome n) :
    aliceDensity n p x = gaussianDensity n (1 - p.val ^ 2)⁻¹ x := by
  rw [aliceDensity_eq, gaussianDensity]
  simp only [mul_pow, mul_inv_rev, inv_pow, inv_inv, div_inv_eq_mul, div_pow]
  ring

/-- The gamma_s^(n) convention: (πs)^(-n) exp(-‖m‖²/s) d^(2n)m. -/
def gaussianLaw (n : ℕ) (s : ℝ) : Measure (Outcome n) :=
  volume.withDensity (fun m => ENNReal.ofReal (gaussianDensity n s m))

theorem gaussianLaw_probability (n : ℕ) {s : ℝ} (hs : 0 < s) :
    IsProbabilityMeasure (gaussianLaw n s) := by
  constructor
  rw [gaussianLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianDensity n hs)
      (Filter.Eventually.of_forall (gaussianDensity_nonneg n hs)),
    integral_gaussianDensity n hs, ENNReal.ofReal_one]

def aliceLaw (n : ℕ) (p : Parameter) : Measure (Outcome n) :=
  volume.withDensity (fun x => ENNReal.ofReal (aliceDensity n p x))

theorem aliceLaw_eq_gaussian (n : ℕ) (p : Parameter) :
    aliceLaw n p = gaussianLaw n (1 - p.val ^ 2)⁻¹ := by
  simp only [aliceLaw, gaussianLaw, aliceDensity_eq_gaussian]

instance aliceLaw_probability (n : ℕ) (p : Parameter) : IsProbabilityMeasure (aliceLaw n p) := by
  rw [aliceLaw_eq_gaussian]
  exact gaussianLaw_probability n (inv_pos.mpr p.gap_pos)

def conjugationIsometry (n : ℕ) : Outcome n ≃ₗᵢ[ℝ] Outcome n where
  toFun := conjugateRecord n
  invFun := conjugateRecord n
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_add' x y := by ext i; simp [conjugateRecord]
  map_smul' c x := by ext i; simp [conjugateRecord, Complex.real_smul]
  norm_map' := conjugateRecord_norm n

theorem real_dimension (n : ℕ) : Module.finrank ℝ (Outcome n) = 2 * n := by
  rw [finrank_real_of_complex]
  simp [Outcome]

end CVQKD.Parallel.SourceReplacement


