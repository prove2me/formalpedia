-- Prove2me | Definitions.hex_06.hex_e0.Def_CVQKD_Invariant_CutoffContinuity
-- name    : CVQKD_Invariant_CutoffContinuity
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:20.411294+00:00
-- url     : https://prove2.me/theorems/06e0c042-fffc-5b3a-9cc1-de7d5d16e859
-- title:
--   CVQKD definitions for Invariant / CutoffContinuity
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Invariant.CutoffContinuity` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `continuous_secondQuantization_ket`, `continuous_substitution_coefficient`, `continuous_substitution_homogeneous`, `finite_occupation_expansion`, `map_universalSubstitution`, `universalSubstitution` (6 declarations in total).
--
--   Mathematically, these definitions belong to the unitary and symplectic invariance lemmas on multi-mode bosonic spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Invariant.CutoffContinuity` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/CutoffContinuity.lean#L12-L86

import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_63.hex_ab.Def_CVQKD_Invariant_PhotonSectors
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open scoped BigOperators Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial
variable {M : Type*} [Fintype M] [DecidableEq M]

/-- Finite polynomial in the one-particle matrix entries for each transformed coefficient. -/
def universalSubstitution : MvPolynomial M ℂ →+* MvPolynomial M (MvPolynomial (M × M) ℂ) :=
  eval₂Hom (MvPolynomial.C.comp MvPolynomial.C)
    (fun i => ∑ j, MvPolynomial.C (MvPolynomial.X (j,i)) * MvPolynomial.X j)

omit [DecidableEq M] in
theorem map_universalSubstitution (A : Matrix M M ℂ) (p : MvPolynomial M ℂ) :
    MvPolynomial.map (eval (fun ij => A ij.1 ij.2)) (universalSubstitution p) =
      linearSubstitution A p := by
  have h : (MvPolynomial.map (eval (fun ij => A ij.1 ij.2))).comp
      (universalSubstitution (M := M)) = (linearSubstitution A).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [universalSubstitution]
    · intro i
      simp [universalSubstitution, linearSubstitution_X, smul_eq_C_mul]
  exact RingHom.congr_fun h p

omit [DecidableEq M] in
theorem continuous_substitution_coefficient (p : MvPolynomial M ℂ) (d : Occupation M) :
    Continuous (fun A : Matrix M M ℂ => coeff d (linearSubstitution A p)) := by
  have h (A : Matrix M M ℂ) : coeff d (linearSubstitution A p) =
      eval (fun ij => A ij.1 ij.2) (coeff d (universalSubstitution p)) := by
    rw [← map_universalSubstitution A p, coeff_map]
  simp_rw [h]
  exact (MvPolynomial.continuous_eval (p := coeff d (universalSubstitution p))).comp (by fun_prop)

omit [Fintype M] in
theorem finite_occupation_expansion (s : Finset (Occupation M)) (x : Space M)
    (hx : ∀ d ∉ s, x d = 0) : x = ∑ d ∈ s, x d • occupationKet d := by
  apply lp.ext
  funext d
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply,
    occupationKet_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with hd
  · rfl
  · exact hx d hd

theorem continuous_substitution_homogeneous {p : MvPolynomial M ℂ} {q : ℕ}
    (hp : p.IsHomogeneous q) :
    Continuous (fun A : Matrix M M ℂ => polynomialVector (linearSubstitution A p)) := by
  let s := (Finsupp.finite_of_degree_eq (σ := M) q).toFinset
  have hx (A : Matrix M M ℂ) : polynomialVector (linearSubstitution A p) =
      ∑ d ∈ s, polynomialVector (linearSubstitution A p) d • occupationKet d := by
    apply finite_occupation_expansion
    intro d hd
    have hdeg : d.degree ≠ q := by simpa [s] using hd
    simp only [polynomialVector_apply, (linearSubstitution_homogeneous A hp).coeff_eq_zero hdeg,
      mul_zero]
  rw [show (fun A : Matrix M M ℂ => polynomialVector (linearSubstitution A p)) =
    (fun A => ∑ d ∈ s, polynomialVector (linearSubstitution A p) d • occupationKet d) from funext hx]
  apply continuous_finsetSum
  intro d _
  have hc := (continuous_const (y := (occupationWeight d : ℂ))).mul
    (continuous_substitution_coefficient p d)
  convert! hc.smul (continuous_const (y := occupationKet d)) using 1
  funext A
  simp only [polynomialVector_apply]
  rfl

theorem continuous_secondQuantization_ket (d : Occupation M) :
    Continuous (fun U : Matrix.unitaryGroup M ℂ => secondQuantization U (occupationKet d)) := by
  let p : MvPolynomial M ℂ := monomial d (occupationWeight d : ℂ)⁻¹
  have hp : polynomialVector p = occupationKet d := by
    simp only [p, polynomialVector_monomial, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (occupationWeight_pos d).ne'), one_smul]
  have h0 : Continuous (fun A : Matrix M M ℂ => polynomialVector (linearSubstitution A p)) :=
    continuous_substitution_homogeneous (p := p) (q := d.degree)
      (isHomogeneous_monomial (occupationWeight d : ℂ)⁻¹ rfl)
  have h := h0.comp
    (continuous_subtype_val : Continuous (fun U : Matrix.unitaryGroup M ℂ => U.val))
  convert! h using 1
  funext U
  exact ((secondQuantization_polynomial U p).symm.trans
    (congrArg (secondQuantization U) hp)).symm

end CVQKD.Invariant


