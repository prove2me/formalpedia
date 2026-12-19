-- Prove2me | Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
-- name    : CVQKD_Parallel_Reconciliation_PrehashKernel
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:29.497622+00:00
-- url     : https://prove2.me/theorems/4bd3f621-6d30-5419-bbbc-4d271fe0c2d6
-- title:
--   CVQKD definitions for Parallel / Reconciliation / PrehashKernel
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.PrehashKernel` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Finite classical outputs are finite-indexed families of the existing `HermitianTC E`. A kernel acts on the full retained continuous record, and the same explicit positive integral is used for a real state and its witness. Specifically, it provides `FiniteClassicalKernel`, `integrable_weighted`, `mapDensity`, `mapDensity_positive`, `weight_le_one` (5 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.PrehashKernel` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Reconciliation/PrehashKernel.lean#L17-L47

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

/-! Finite classical outputs are finite-indexed families of the existing
`HermitianTC E`. A kernel acts on the full retained continuous record, and the
same explicit positive integral is used for a real state and its witness. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap

variable {X I E : Type*} [MeasurableSpace X] [Fintype I]
  {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- A finite, possibly aborting classical transition on the full record.
Missing mass is abort; no accepted state is renormalised. -/
structure FiniteClassicalKernel (X I : Type*) [MeasurableSpace X] [Fintype I] where
  weight : I → X → ℝ
  measurable : ∀ i, Measurable (weight i)
  nonneg : ∀ i x, 0 ≤ weight i x
  total_le_one : ∀ x, ∑ i, weight i x ≤ 1

namespace FiniteClassicalKernel

theorem weight_le_one (K : FiniteClassicalKernel X I) (i : I) (x : X) :
    K.weight i x ≤ 1 := by
  exact (Finset.single_le_sum (fun j _ => K.nonneg j x) (Finset.mem_univ i)).trans
    (K.total_le_one x)

/-- Actual finite output family, formed by positive trace-class integration. -/
def mapDensity (K : FiniteClassicalKernel X I) (f : X → HermitianTC E)
    (μ : Measure X) : I → HermitianTC E :=
  fun i => densityIntegral (selectedDensity (K.weight i) f) μ

theorem integrable_weighted (K : FiniteClassicalKernel X I)
    {f : X → HermitianTC E} (hf : Integrable f μ) (i : I) :
    Integrable (selectedDensity (K.weight i) f) μ :=
  selectedDensity_integrable (K.measurable i).aestronglyMeasurable
    (Eventually.of_forall (K.nonneg i)) (Eventually.of_forall (K.weight_le_one i)) hf

theorem mapDensity_positive (K : FiniteClassicalKernel X I)
    {f : X → HermitianTC E} (hf : Integrable f μ)
    (hp : ∀ᵐ x ∂μ, Positive (f x)) (i : I) : Positive (K.mapDensity f μ i) :=
  densityIntegral_positive (K.integrable_weighted hf i)
    (selectedDensity_positive (Eventually.of_forall (K.nonneg i)) hp)

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/

end FiniteClassicalKernel
end CVQKD.Parallel.Reconciliation


