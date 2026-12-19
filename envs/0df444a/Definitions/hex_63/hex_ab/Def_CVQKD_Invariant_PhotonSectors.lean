-- Prove2me | Definitions.hex_63.hex_ab.Def_CVQKD_Invariant_PhotonSectors
-- name    : CVQKD_Invariant_PhotonSectors
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:54.291482+00:00
-- url     : https://prove2.me/theorems/63abff35-619a-5702-9073-0b3629abd0d0
-- title:
--   CVQKD definitions for Invariant / PhotonSectors
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Invariant.PhotonSectors` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `homogeneous_vector_projection`, `linearSubstitution_homogeneous`, `photonCutoffPolynomial`, `secondQuantization_commutes_degreeProjection` (4 declarations in total).
--
--   Mathematically, these definitions belong to the unitary and symplectic invariance lemmas on multi-mode bosonic spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Invariant.PhotonSectors` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/PhotonSectors.lean#L10-L68

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_1b.hex_ee.Def_CVQKD_Invariant_PassiveAction
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial
variable {M : Type*} [Fintype M] [DecidableEq M]

omit [DecidableEq M] in
theorem linearSubstitution_homogeneous (A : Matrix M M ℂ) {p : MvPolynomial M ℂ}
    {q : ℕ} (hp : p.IsHomogeneous q) : (linearSubstitution A p).IsHomogeneous q := by
  have h := hp.aeval (fun i => ∑ j, A j i • X j) (n := 1) (fun i =>
    IsHomogeneous.sum _ _ _ (fun j _ => by
      rw [smul_eq_C_mul]
      exact (isHomogeneous_X ℂ j).C_mul (A j i)))
  simpa only [one_mul, linearSubstitution] using h

omit [Fintype M] in
theorem homogeneous_vector_projection {p : MvPolynomial M ℂ} {q : ℕ}
    (hp : p.IsHomogeneous q) (P : ℕ → Prop) :
    occupationProjection (fun d : Occupation M => P d.degree) (polynomialVector p) =
      if P q then polynomialVector p else 0 := by
  classical
  apply lp.ext
  funext d
  rw [occupationProjection_apply]
  by_cases hd : d.degree = q
  · split_ifs <;> simp_all
  · have hz : polynomialVector p d = 0 := by simp [polynomialVector_apply, hp.coeff_eq_zero hd]
    split_ifs <;> simp_all

theorem secondQuantization_commutes_degreeProjection (U : Matrix.unitaryGroup M ℂ)
    (P : ℕ → Prop) :
    (secondQuantization U).comp (occupationProjection (fun d : Occupation M => P d.degree)) =
      (occupationProjection (fun d : Occupation M => P d.degree)).comp (secondQuantization U) := by
  classical
  ext x : 1
  refine (polynomialVector_denseRange (M := M)).induction_on x
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro p
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, ContinuousLinearMap.comp_apply] at *
  | monomial d a =>
    simp only [ContinuousLinearMap.comp_apply, secondQuantization_polynomial]
    have hd : (monomial d a : MvPolynomial M ℂ).IsHomogeneous d.degree :=
      isHomogeneous_monomial a rfl
    rw [homogeneous_vector_projection hd,
      homogeneous_vector_projection (linearSubstitution_homogeneous U hd)]
    split_ifs
    · exact secondQuantization_polynomial U _
    · exact map_zero _

/-- Every actual finite photon cutoff vector is a polynomial vector. -/
def photonCutoffPolynomial (n Q : ℕ) (x : PhysicalSpace n) :
    MvPolynomial (PhysicalModes n) ℂ :=
  ∑ d ∈ (Finsupp.finite_of_degree_le (σ := PhysicalModes n) Q).toFinset,
    monomial d (x d / (occupationWeight d : ℂ))

end CVQKD.Invariant


