-- Prove2me | Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
-- name    : CVQKD_Parallel_SourceReplacement_Vector
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:22:51.191514+00:00
-- url     : https://prove2.me/theorems/2746919f-c343-5eac-b5c1-ff12c527837c
-- title:
--   CVQKD definitions for Parallel / SourceReplacement / Vector
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.SourceReplacement.Vector` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. The literal n-copy two-mode squeezed source in the existing completed occupation tensor, and Alice's actual optical partial bra. Specifically, it provides `Parameter`, `gap_pos`, `square_lt_one`, `aliceBra_coefficient`, `aliceBra_source`, `conditionalScalar`, `conjugateRecord`, `conjugateRecord_apply`, `conjugateRecord_norm`, `exponentialCoeff_preparation`, and 12 further auxiliary declarations (22 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.SourceReplacement.Vector` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/SourceReplacement/Vector.lean#L13-L167

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! The literal n-copy two-mode squeezed source in the existing completed
occupation tensor, and Alice's actual optical partial bra. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

/-- The physical parameter, with the strict manuscript range. -/
structure Parameter where
  val : ℝ
  pos : 0 < val
  lt_one : val < 1

namespace Parameter

theorem gap_pos (p : Parameter) : 0 < 1 - p.val ^ 2 := by
  nlinarith [p.pos, p.lt_one]

theorem square_lt_one (p : Parameter) : p.val ^ 2 < 1 := by
  linarith [p.gap_pos]

end Parameter

/-- The actual tensor coefficient: one normalized geometric factor per mode. -/
def sourceCoeff (n : ℕ) (p : Parameter) (d : Occupation (Fin n)) : ℂ :=
  ∏ i, ((Real.sqrt (1 - p.val ^ 2) : ℂ) * (p.val : ℂ) ^ d i)

theorem sourceCoeff_norm_sq (n : ℕ) (p : Parameter) (d : Occupation (Fin n)) :
    ‖sourceCoeff n p d‖ ^ 2 = ∏ i, ((1 - p.val ^ 2) * (p.val ^ 2) ^ d i) := by
  simp only [sourceCoeff, norm_prod, ← Finset.prod_pow, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt p.gap_pos.le,
    norm_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm (d i) 2, pow_mul, sq_abs]

/-- Exact normalization of the occupation series, including n = 0. -/
theorem hasSum_sourceCoeff_norm_sq (n : ℕ) (p : Parameter) :
    HasSum (fun d => ‖sourceCoeff n p d‖ ^ 2) 1 := by
  have hs : HasSum (fun k : ℕ => (1 - p.val ^ 2) * (p.val ^ 2) ^ k) 1 := by
    have h := (hasSum_geometric_of_lt_one (sq_nonneg p.val) p.square_lt_one).mul_left
      (1 - p.val ^ 2)
    simpa only [mul_inv_cancel₀ p.gap_pos.ne'] using h
  have hf : Summable (fun k : ℕ => ‖(1 - p.val ^ 2) * (p.val ^ 2) ^ k‖) := by
    simpa only [Real.norm_of_nonneg (mul_nonneg p.gap_pos.le (pow_nonneg (sq_nonneg _) _))]
      using hs.summable
  simpa only [sourceCoeff_norm_sq, Finset.prod_const_one] using
    hasSum_occupation_prod (fun _ : Fin n => fun k => (1 - p.val ^ 2) * (p.val ^ 2) ^ k)
      (fun _ => (1 : ℝ)) (fun _ => hf) (fun _ => hs)

@[simp] theorem occupationKet_norm (n : ℕ) (d : Occupation (Fin n)) :
    ‖occupationKet d‖ = 1 := by
  nlinarith [occupationKet_norm_sq d, norm_nonneg (occupationKet d)]

/-- Alice occupation d holds the transmitted occupation ket d, with the literal
normalized n-copy squeezed coefficient. This is the existing EveSpace tensor. -/
def source (n : ℕ) (p : Parameter) :
    EveSpace (Occupation (Fin n)) (Space (Fin n)) := by
  refine ⟨fun d => sourceCoeff n p d • occupationKet d, memℓp_gen ?_⟩
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, occupationKet_norm, mul_one] using
    (hasSum_sourceCoeff_norm_sq n p).summable

@[simp] theorem source_apply (n : ℕ) (p : Parameter) (d : Occupation (Fin n)) :
    source n p d = sourceCoeff n p d • occupationKet d := rfl

@[simp] theorem source_norm (n : ℕ) (p : Parameter) : ‖source n p‖ = 1 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    (source n p)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, source_apply, norm_smul,
    occupationKet_norm, mul_one, (hasSum_sourceCoeff_norm_sq n p).tsum_eq] at h
  nlinarith [norm_nonneg (source n p)]

/-- Conjugation of all classical optical amplitudes. -/
def conjugateRecord (n : ℕ) (x : Outcome n) : Outcome n :=
  WithLp.toLp 2 (fun i => conj (x i))

@[simp] theorem conjugateRecord_apply (n : ℕ) (x : Outcome n) (i : Fin n) :
    conjugateRecord n x i = conj (x i) := rfl

@[simp] theorem conjugateRecord_norm (n : ℕ) (x : Outcome n) :
    ‖conjugateRecord n x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [PiLp.norm_sq_eq_of_L2, conjugateRecord_apply, RCLike.norm_conj]

/-- Literal prepare-and-measure optical amplitude. -/
def preparation (n : ℕ) (p : Parameter) (x : Outcome n) : Outcome n :=
  (p.val : ℂ) • conjugateRecord n x

theorem preparation_norm_sq (n : ℕ) (p : Parameter) (x : Outcome n) :
    ‖preparation n p x‖ ^ 2 = p.val ^ 2 * ‖x‖ ^ 2 := by
  simp only [preparation, norm_smul, mul_pow, conjugateRecord_norm,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- The real positive scalar in the exact conditional vector formula. -/
def conditionalScalar (n : ℕ) (p : Parameter) (x : Outcome n) : ℝ :=
  (Real.sqrt (1 - p.val ^ 2)) ^ n * Real.exp (-(1 - p.val ^ 2) * ‖x‖ ^ 2 / 2)

theorem sourceCoeff_eq (n : ℕ) (p : Parameter) (d : Occupation (Fin n)) :
    sourceCoeff n p d = (Real.sqrt (1 - p.val ^ 2) : ℂ) ^ n *
      ∏ i, (p.val : ℂ) ^ d i := by
  simp only [sourceCoeff, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem source_coordinate (n : ℕ) (p : Parameter) (b : Occupation (Fin n)) :
    eveCoordinate (occupationKet b) (source n p) = sourceCoeff n p b • occupationKet b := by
  ext d
  simp only [eveCoordinate_apply, source_apply, inner_smul_right,
    occupationKet_inner_vector, occupationKet_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp_all

/-- The partial bra is computed against the actual completed source. -/
theorem aliceBra_coefficient (n : ℕ) (p : Parameter) (x : Outcome n)
    (d : Occupation (Fin n)) :
    eveBra (opticalCoherent x) (source n p) d =
      sourceCoeff n p d * conj (opticalCoeff x d) := by
  rw [← occupationKet_inner_vector d, inner_eveBra, source_coordinate,
    inner_smul_right, opticalCoherent_inner_occupationKet]

theorem exponentialCoeff_preparation (n : ℕ) (p : Parameter) (x : Outcome n)
    (d : Occupation (Fin n)) :
    exponentialCoeff (preparation n p x) d =
      (∏ i, (p.val : ℂ) ^ d i) * conj (exponentialCoeff x d) := by
  simp only [exponentialCoeff, preparation, PiLp.smul_apply, smul_eq_mul,
    conjugateRecord_apply, mul_pow, Finset.prod_mul_distrib, map_div₀, map_prod,
    map_pow, Complex.conj_ofReal]
  ring

theorem sourceCoeff_mul_bra (n : ℕ) (p : Parameter) (x : Outcome n)
    (d : Occupation (Fin n)) :
    sourceCoeff n p d * conj (opticalCoeff x d) =
      (conditionalScalar n p x : ℂ) * opticalCoeff (preparation n p x) d := by
  have he : Real.exp (-‖x‖ ^ 2 / 2) =
      Real.exp (-(1 - p.val ^ 2) * ‖x‖ ^ 2 / 2) *
        Real.exp (-(p.val ^ 2 * ‖x‖ ^ 2) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [sourceCoeff_eq, opticalCoeff, opticalCoeff, preparation_norm_sq,
    exponentialCoeff_preparation]
  simp only [conditionalScalar, map_mul, Complex.conj_ofReal, he, Complex.ofReal_mul,
    Complex.ofReal_pow]
  ring

/-- Exact conditional source vector at every record, before normalization or attack. -/
theorem aliceBra_source (n : ℕ) (p : Parameter) (x : Outcome n) :
    eveBra (opticalCoherent x) (source n p) =
      (conditionalScalar n p x : ℂ) • opticalCoherent (preparation n p x) := by
  ext d
  rw [aliceBra_coefficient]
  simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, opticalCoherent_apply] using
    sourceCoeff_mul_bra n p x d

end CVQKD.Parallel.SourceReplacement


