-- Prove2me | Definitions.hex_ef.hex_99.Def_CVQKD_Invariant_PhysicalInterfaces
-- name    : CVQKD_Invariant_PhysicalInterfaces
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:40.613031+00:00
-- url     : https://prove2.me/theorems/ef99bd9f-8220-527b-9969-1b3c1f45957d
-- title:
--   CVQKD definitions for Invariant / PhysicalInterfaces
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Invariant.PhysicalInterfaces` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `abPhotonCutoff`, `abPhotonDegree`, `ab_add_copy_degree`, `copyPhotonCutoff`, `copyPhotonDegree`, `polynomialVector_variable` (6 declarations in total).
--
--   Mathematically, these definitions belong to the unitary and symplectic invariance lemmas on multi-mode bosonic spaces layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Invariant.PhysicalInterfaces` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Invariant/PhysicalInterfaces.lean#L8-L44

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial

@[simp] theorem polynomialVector_variable {M : Type*} [DecidableEq M] (i : M) :
    polynomialVector (X i : MvPolynomial M ℂ) = occupationKet (Finsupp.single i 1) := by
  rw [X, polynomialVector_monomial]
  simp [occupationWeight, occupationFactorial, Finsupp.prod_single_index]

/-- A=c₁ and B=d₁, in the original physical mode labels. -/
def abPhotonDegree {n : ℕ} (d : Occupation (PhysicalModes n)) : ℕ :=
  ∑ r, (d (Sum.inl (r,0)) + d (Sum.inr (r,0)))

/-- A′=d₂ and B′=c₂, in the original physical mode labels. -/
def copyPhotonDegree {n : ℕ} (d : Occupation (PhysicalModes n)) : ℕ :=
  ∑ r, (d (Sum.inl (r,1)) + d (Sum.inr (r,1)))

theorem ab_add_copy_degree {n : ℕ} (d : Occupation (PhysicalModes n)) :
    abPhotonDegree d + copyPhotonDegree d = d.degree := by
  simp only [abPhotonDegree, copyPhotonDegree, Finsupp.degree_eq_sum,
    Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
    Finset.sum_add_distrib]
  omega

def abPhotonCutoff (n K : ℕ) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  occupationProjection (fun d : Occupation (PhysicalModes n) => abPhotonDegree d ≤ K)

def copyPhotonCutoff (n K : ℕ) : PhysicalSpace n →L[ℂ] PhysicalSpace n :=
  occupationProjection (fun d : Occupation (PhysicalModes n) => copyPhotonDegree d ≤ K)

end CVQKD.Invariant


