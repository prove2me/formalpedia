-- Prove2me | Definitions.hex_a2.hex_4a.Def_CVQKD_Discrete_Correction_Correction
-- name    : CVQKD_Discrete_Correction_Correction
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:39:11.673527+00:00
-- url     : https://prove2.me/theorems/a24a9540-080f-5eaa-9c21-cb93fb6b7707
-- title:
--   CVQKD definitions for Discrete / Correction / Correction
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Correction.Correction` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `coldDrop`, `conditional_product` (2 declarations in total).
--
--   Mathematically, these definitions belong to the enclosing-interval endpoint bounds converting interval tests into exact covariance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Correction.Correction` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Correction/Correction.lean#L43-L51

import Definitions.hex_47.hex_61.Def_CVQKD_Discrete_Correction_Slope
import Definitions.hex_ca.hex_06.Def_CVQKD_Discrete_Covariance_Security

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
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

/-- Occupation removed by the normalized conditional thermal power. -/
def coldDrop (t x : ℝ) :=
  t/(1-t) - t^(1+x)/(1-t^(1+x))

theorem conditional_product {t x : ℝ} (ht : 0 ≤ t) (hx : 0 < x) :
    t^(1+x) = t * geometricRatio t x := by
  rcases ht.eq_or_lt with he|he
  · rw [← he,Real.zero_rpow (by positivity : 1+x ≠ 0),zero_mul]
  · rw [geometricRatio,if_neg he.ne',Real.rpow_add he,Real.rpow_one]

end CVQKD.Discrete


