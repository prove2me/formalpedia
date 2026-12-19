-- Prove2me | Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
-- name    : CVQKD_Parallel_Reconciliation_PrehashIntegral
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:29:55.882906+00:00
-- url     : https://prove2.me/theorems/5ea3eaa6-4077-5655-943d-e7668a689ad6
-- title:
--   CVQKD definitions for Parallel / Reconciliation / PrehashIntegral
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.Reconciliation.PrehashIntegral` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Actual positive trace-class integration for the reconciliation interface. The norm is the existing Hermitian trace norm. No completeness of the infinite-dimensional trace-class type and no finite Eve dimension are assumed. Specifically, it provides `selectedDensity`, `selectedDensity_integrable`, `selectedDensity_positive` (3 declarations in total).
--
--   Mathematically, these definitions belong to the parallel information reconciliation, verification tagging, and leftover-hashing privacy amplification layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.Reconciliation.PrehashIntegral` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Reconciliation/PrehashIntegral.lean#L57-L77

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_31.hex_8e.Def_CVQKD_TraceClass_PositiveFields
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

/-! Actual positive trace-class integration for the reconciliation interface.
The norm is the existing Hermitian trace norm. No completeness of the
infinite-dimensional trace-class type and no finite Eve dimension are assumed. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
namespace CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap

variable {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

/-- A bounded measurable selection retains its original, unnormalised density. -/
def selectedDensity (a : X → ℝ) (f : X → HermitianTC E) : X → HermitianTC E :=
  fun x => a x • f x

/- The scoped unusedSectionVars settings retain the exact hypotheses of
the reviewed W4 handoff; they do not relax proof or axiom checking. -/
set_option linter.unusedSectionVars false in
theorem selectedDensity_integrable {a : X → ℝ} {f : X → HermitianTC E}
    (ha : AEStronglyMeasurable a μ) (ha0 : ∀ᵐ x ∂μ, 0 ≤ a x)
    (ha1 : ∀ᵐ x ∂μ, a x ≤ 1) (hf : Integrable f μ) :
    Integrable (selectedDensity a f) μ := by
  exact hf.bdd_smul 1 ha (by
    filter_upwards [ha0, ha1] with x h0 h1
    simpa only [Real.norm_of_nonneg h0] using h1)

set_option linter.unusedSectionVars false in
theorem selectedDensity_positive {a : X → ℝ} {f : X → HermitianTC E}
    (ha0 : ∀ᵐ x ∂μ, 0 ≤ a x) (hfp : ∀ᵐ x ∂μ, Positive (f x)) :
    ∀ᵐ x ∂μ, Positive (selectedDensity a f x) := by
  filter_upwards [ha0, hfp] with x ha hf
  exact hf.smul ha

end CVQKD.Parallel.Reconciliation


