-- Prove2me | Definitions.hex_ca.hex_06.Def_CVQKD_Discrete_Covariance_Security
-- name    : CVQKD_Discrete_Covariance_Security
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:37:01.9404+00:00
-- url     : https://prove2.me/theorems/ca0614df-fd94-5ae8-9936-931aaffa5008
-- title:
--   CVQKD definitions for Discrete / Covariance / Security
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Covariance.Security` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `CovarianceTest`, `covarianceFactor`, `geometricRatio`, `geometricRatio_spec` (4 declarations in total).
--
--   Mathematically, these definitions belong to the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Covariance.Security` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Security.lean#L19-L36

import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions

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
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

/-- Use the identity effect for a vacuum conditional state. Zero
eigenvalues contribute no mass to the overlap with its columns. -/
def geometricRatio (t x : ℝ) : ℝ := if t = 0 then 1 else t^x

def covarianceFactor (Λ : ParameterMatrix) (x : ℝ) :=
  jointMoment Λ x (geometricRatio (conditionalRatio Λ) x)

theorem geometricRatio_spec {t x : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hx : 0 < x) :
    0 < geometricRatio t x ∧ geometricRatio t x ≤ 1 ∧ t^x ≤ geometricRatio t x := by
  rcases ht.eq_or_lt with he|he
  · rw [← he,geometricRatio,if_pos rfl,Real.zero_rpow hx.ne']
    norm_num
  rw [geometricRatio,if_neg he.ne']
  exact ⟨Real.rpow_pos_of_pos he _,(Real.rpow_lt_one ht ht' hx).le,le_rfl⟩

def CovarianceTest (n : ℕ) (η R δ : ℝ) (G : Set ParameterMatrix) : Prop :=
  ∀ Λ ∈ truncatedDomain η, Λ ∈ G → ∃ x : ℝ, 0 < x ∧ x < 1 ∧
    R^(-x) * (covarianceFactor Λ x)^n ≤ δ

end CVQKD.Discrete


