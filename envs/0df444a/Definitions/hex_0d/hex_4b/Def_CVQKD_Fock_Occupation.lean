-- Prove2me | Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
-- name    : CVQKD_Fock_Occupation
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:06.997361+00:00
-- url     : https://prove2.me/theorems/0d4ba72e-21cf-56eb-bbaf-3312e4359da8
-- title:
--   CVQKD definitions for Fock / Occupation
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Fock.Occupation` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `Occupation`, `Space`, `occupationFactorial`, `occupationFactorial_add_single`, `occupationFactorial_pos`, `occupationFactorial_zero`, `occupationKet`, `occupationKet_apply`, `occupationKet_inner`, `occupationKet_inner_vector`, and 12 further auxiliary declarations (22 declarations in total).
--
--   Mathematically, these definitions belong to the bosonic Fock-space modes, coherent states, and creation/annihilation constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Fock.Occupation` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/Occupation.lean#L12-L137

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.MvPolynomial.Homogeneous

noncomputable section
open scoped ComplexConjugate BigOperators
open MvPolynomial
namespace CVQKD.Fock

abbrev Occupation (M : Type*) := M →₀ ℕ
abbrev Space (M : Type*) := lp (fun _ : Occupation M => ℂ) 2

variable {M : Type*} [DecidableEq M]

def occupationKet (d : Occupation M) : Space M := lp.single 2 d 1

def occupationFactorial (d : Occupation M) : ℕ := d.prod fun _ m => m.factorial

def occupationWeight (d : Occupation M) : ℝ := Real.sqrt (occupationFactorial d)

@[simp] theorem occupationKet_apply (d e : Occupation M) :
    occupationKet d e = if e = d then 1 else 0 := by
  simp [occupationKet, lp.single_apply, Pi.single_apply, eq_comm]

@[simp] theorem occupationKet_inner (d e : Occupation M) :
    inner ℂ (occupationKet d) (occupationKet e) = if d = e then 1 else 0 := by
  simp [occupationKet, lp.inner_single_left, lp.single_apply, Pi.single_apply]

omit [DecidableEq M] in
theorem occupationFactorial_pos (d : Occupation M) : 0 < occupationFactorial d := by
  exact Finset.prod_pos fun _ _ => Nat.factorial_pos _

omit [DecidableEq M] in
theorem occupationWeight_pos (d : Occupation M) : 0 < occupationWeight d := by
  exact Real.sqrt_pos.2 (Nat.cast_pos.2 (occupationFactorial_pos d))

omit [DecidableEq M] in
@[simp] theorem occupationWeight_sq (d : Occupation M) :
    occupationWeight d ^ 2 = (occupationFactorial d : ℝ) := by
  exact Real.sq_sqrt (Nat.cast_nonneg _)

def polynomialVector : MvPolynomial M ℂ →ₗ[ℂ] Space M :=
  (Finsupp.linearCombination ℂ fun d => (occupationWeight d : ℂ) • occupationKet d).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

@[simp] theorem polynomialVector_monomial (d : Occupation M) (a : ℂ) :
    polynomialVector (monomial d a) = (a * (occupationWeight d : ℂ)) • occupationKet d := by
  change Finsupp.linearCombination ℂ
    (fun e => (occupationWeight e : ℂ) • occupationKet e) (Finsupp.single d a) = _
  rw [Finsupp.linearCombination_single, smul_smul]

@[simp] theorem polynomialVector_apply (p : MvPolynomial M ℂ) (d : Occupation M) :
    polynomialVector p d = (occupationWeight d : ℂ) * coeff d p := by
  classical
  simp only [polynomialVector, LinearMap.comp_apply, LinearEquiv.coe_coe,
    AddMonoidAlgebra.coeffLinearEquiv_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, occupationKet_apply,
    smul_eq_mul]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with h
  · exact mul_comm _ _
  · have hd : coeff d p = 0 := by simpa only [MvPolynomial.coeff, Finsupp.mem_support_iff, not_not] using h
    simp [hd]

@[simp] theorem occupationKet_inner_vector (d : Occupation M) (v : Space M) :
    inner ℂ (occupationKet d) v = v d := by
  simp [occupationKet, lp.inner_single_left]

omit [DecidableEq M] in
@[simp] theorem occupationWeight_mul_self (d : Occupation M) :
    (occupationWeight d : ℂ) * (occupationWeight d : ℂ) = (occupationFactorial d : ℂ) := by
  exact_mod_cast (show occupationWeight d * occupationWeight d = (occupationFactorial d : ℝ) by
    simpa only [pow_two] using occupationWeight_sq d)

theorem polynomialVector_monomial_inner (d : Occupation M) (a : ℂ)
    (q : MvPolynomial M ℂ) :
    inner ℂ (polynomialVector (monomial d a)) (polynomialVector q) =
      conj a * (occupationFactorial d : ℂ) * coeff d q := by
  rw [polynomialVector_monomial, inner_smul_left, occupationKet_inner_vector,
    polynomialVector_apply]
  simp only [map_mul, Complex.conj_ofReal]
  rw [← mul_assoc, mul_assoc (conj a), occupationWeight_mul_self]

omit [DecidableEq M] in
@[simp] theorem occupationFactorial_zero : occupationFactorial (0 : Occupation M) = 1 := by
  simp [occupationFactorial]

omit [DecidableEq M] in
@[simp] theorem occupationWeight_zero : occupationWeight (0 : Occupation M) = 1 := by
  simp [occupationWeight]

@[simp] theorem polynomialVector_one : polynomialVector (1 : MvPolynomial M ℂ) = occupationKet 0 := by
  rw [MvPolynomial.one_def, polynomialVector_monomial]
  simp

@[simp] theorem occupationKet_norm_sq (d : Occupation M) : ‖occupationKet d‖ ^ 2 = 1 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), occupationKet_inner]
  simp

omit [DecidableEq M] in
theorem occupationFactorial_add_single (d : Occupation M) (i : M) :
    occupationFactorial (d + Finsupp.single i 1) = (d i + 1) * occupationFactorial d := by
  have h0 := Finsupp.mul_prod_erase' d i (fun _ m => m.factorial) (by simp)
  have h1 := Finsupp.mul_prod_erase' (d + Finsupp.single i 1) i
    (fun _ m => m.factorial) (by simp)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.erase_add,
    Finsupp.erase_single, add_zero] at h1
  unfold occupationFactorial
  rw [← h1, Nat.factorial_succ, mul_assoc, h0]

/-- Multiplication by a physical variable and partial differentiation are adjoint
on finite polynomials with the actual occupation-number inner product. This
statement concerns finite vectors, not an unbounded operator on all of Fock space. -/
theorem polynomialVector_X_adjoint (i : M) (p q : MvPolynomial M ℂ) :
    inner ℂ (polynomialVector (X i * p)) (polynomialVector q) =
      inner ℂ (polynomialVector p) (polynomialVector (pderiv i q)) := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp only [mul_add, map_add, inner_add_left, h₁, h₂]
  | monomial d a =>
    rw [X, monomial_mul, one_mul, add_comm (Finsupp.single i 1),
      polynomialVector_monomial_inner, polynomialVector_monomial_inner,
      coeff_pderiv, occupationFactorial_add_single]
    push_cast
    ring

end CVQKD.Fock


