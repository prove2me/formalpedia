-- Prove2me | Definitions.hex_e7.hex_b4.Def_CVQKD_Discrete_Radial_Grade
-- name    : CVQKD_Discrete_Radial_Grade
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:42:25.666159+00:00
-- url     : https://prove2.me/theorems/e7b4bbe8-50c4-5e92-b54d-fbf03ed81cb2
-- title:
--   CVQKD definitions for Discrete / Radial / Grade
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Radial.Grade` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `gradeList`, `gradePoly`, `gradePoly_homogeneous`, `photons`, `raisedGrade`, `raisedGrade_apply` (6 declarations in total).
--
--   Mathematically, these definitions belong to the formalized continuous-variable quantum key distribution infrastructure layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Radial.Grade` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Radial/Grade.lean#L22-L67

import Definitions.hex_02.hex_f6.Def_CVQKD_Discrete_Radial_Pair
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

open MvPolynomial
variable {M : Type*} [Fintype M] [DecidableEq M]

def photons (M : Type*) (p : ℕ → Prop) : Space M →L[ℂ] Space M :=
  occupationProjection (fun d : Occupation M => p d.degree)

def gradeList (M : Type*) [Fintype M] (q : ℕ) :=
  (Finsupp.finite_of_degree_le (σ := M) q).toFinset.filter (fun d => d.degree = q)

def gradePoly (q : ℕ) (x : Space M) : MvPolynomial M ℂ :=
  ∑ d ∈ gradeList M q, monomial d (x d / (occupationWeight d : ℂ))

omit [DecidableEq M] in
theorem gradePoly_homogeneous (q : ℕ) (x : Space M) : (gradePoly q x).IsHomogeneous q := by
  apply IsHomogeneous.sum
  intro i hi
  exact isHomogeneous_monomial _ (Finset.mem_filter.mp hi).2

def raisedGrade (n q : ℕ) : Space (ABModes n) →L[ℂ] Space (ABModes n) :=
  ∑ d ∈ gradeList (ABModes n) q, InnerProductSpace.rankOne ℂ
    (polynomialVector (radialPair n * monomial d (occupationWeight d : ℂ)⁻¹))
    (occupationKet d)

theorem raisedGrade_apply (n q : ℕ) (x : Space (ABModes n)) :
    raisedGrade n q x = polynomialVector (radialPair n * gradePoly q x) := by
  rw [raisedGrade, sum_apply, gradePoly,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [InnerProductSpace.rankOne_apply,occupationKet_inner_vector,← map_smul,
    ← mul_smul_comm,← map_smul,smul_eq_mul,div_eq_mul_inv]

end CVQKD.Discrete


