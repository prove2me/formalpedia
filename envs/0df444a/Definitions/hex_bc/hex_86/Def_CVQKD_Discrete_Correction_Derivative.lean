-- Prove2me | Definitions.hex_bc.hex_86.Def_CVQKD_Discrete_Correction_Derivative
-- name    : CVQKD_Discrete_Correction_Derivative
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:39:56.402163+00:00
-- url     : https://prove2.me/theorems/bc861875-7cde-5b3f-abca-0509f23f3296
-- title:
--   CVQKD definitions for Discrete / Correction / Derivative
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Correction.Derivative` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `thermalReciprocal`, `thermalReciprocal_at` (2 declarations in total).
--
--   Mathematically, these definitions belong to the enclosing-interval endpoint bounds converting interval tests into exact covariance tests layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Correction.Derivative` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Correction/Derivative.lean#L19-L26

import Definitions.hex_69.hex_15.Def_CVQKD_Discrete_Correction_Compare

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

open CVQKD.Invariant
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

def thermalReciprocal (s t : ℝ) := 1/(1-t^s)

theorem thermalReciprocal_at {t s : ℝ} (ht : 0 ≤ t) (ht' : t < 1) (hs : 0 < s) :
    ContinuousAt (thermalReciprocal s) t := by
  have he : ContinuousAt (fun y : ℝ => y^s) t :=
    continuousAt_id.rpow_const (Or.inr hs.le)
  exact continuousAt_const.div (continuousAt_const.sub he)
    (sub_pos.mpr (Real.rpow_lt_one ht ht' hs)).ne'

end CVQKD.Discrete


