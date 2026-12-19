-- Prove2me | Definitions.hex_6d.hex_f6.Def_CVQKD_Discrete_Projection_Pair
-- name    : CVQKD_Discrete_Projection_Pair
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:21.777345+00:00
-- url     : https://prove2.me/theorems/6df66003-5666-5f50-8da3-2706a7e98a0f
-- title:
--   CVQKD definitions for Discrete / Projection / Pair
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Discrete.Projection.Pair` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `Compatible`, `gap`, `map`, `right`, `pairForm` (5 declarations in total).
--
--   Mathematically, these definitions belong to the filtered-wave projections, trace bounds, thermal/filter test criteria, and witness extraction layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Discrete.Projection.Pair` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Projection/Pair.lean#L21-L47

import Definitions.hex_95.hex_94.Def_CVQKD_Discrete_Assembly_Coefficient
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_38.hex_af.Def_CVQKD_Discrete_Assembly_Pointwise
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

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

/-- The gap field d is an unnormalized squared amplitude difference.
All three fields can already have passed through a positive map. -/
def pairForm (x y d : HermitianTC H) (a b : ℝ) :=
  (a*b) • d + (a*(a-b)) • x + (b*(b-a)) • y

def Compatible (x y d : HermitianTC H) : Prop :=
  ∀ a b, Positive (pairForm x y d a b)

variable {x y d : HermitianTC H}

omit [CompleteSpace H] in
theorem Compatible.right (h : Compatible x y d) : Positive y := by
  simpa [pairForm] using h 0 1

omit [CompleteSpace H] in
theorem Compatible.gap (h : Compatible x y d) : Positive d := by
  simpa [pairForm] using h 1 1

omit [CompleteSpace H] [CompleteSpace E] in
theorem Compatible.map (h : Compatible x y d) (Φ : HermitianTC H →ₗ[ℝ] HermitianTC E)
    (hp : ∀ a, Positive a → Positive (Φ a)) : Compatible (Φ x) (Φ y) (Φ d) := by
  intro a b
  simpa only [pairForm,map_add,map_smul] using hp _ (h a b)

end CVQKD.Discrete


