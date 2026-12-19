-- Prove2me | Definitions.hex_3e.hex_1a.Def_CVQKD_Parallel_ClippingAssembly_Acceptance
-- name    : CVQKD_Parallel_ClippingAssembly_Acceptance
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:16:12.310723+00:00
-- url     : https://prove2.me/theorems/3e1a5b80-fff7-5cb9-9105-c75c74042d55
-- title:
--   CVQKD Gaussian definitions for Parallel / ClippingAssembly / Acceptance
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.ClippingAssembly.Acceptance` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Acceptance is applied only after the unrestricted estimates. The full classical record space and subnormalization are preserved. Specifically, it provides `acceptedWitness`, `acceptedWitness_fiber_integrable`, `indicator_operator_le`, `indicator_positive` (4 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.ClippingAssembly.Acceptance` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/ClippingAssembly/Acceptance.lean#L13-L70

import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_66.hex_06.Def_CVQKD_Parallel_ClippingAssembly_ActualDensity
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Acceptance is applied only after the unrestricted estimates. The full
classical record space and subnormalization are preserved. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory MeasureTheory.Measure Filter
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Operator CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry ContinuousLinearMap

/-- Original measurable acceptance event applied to the full witness. -/
def acceptedWitness (n : ℕ) (A : Set (Records n)) (Λ : ParameterMatrix)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) :
    Records n → HermitianTC (CanonicalCopy n) := A.indicator (fullWitness n Λ F G)

section Indicator
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [MeasurableSpace X] [CompleteSpace H] in
theorem indicator_positive {f : X → HermitianTC H} (hf : ∀ x, Positive (f x))
    (A : Set X) (x : X) : Positive (A.indicator f x) := by
  classical
  by_cases hx : x ∈ A
  · simpa only [Set.indicator_of_mem hx] using hf x
  · simp only [Set.indicator_of_notMem hx]
    exact positive_zero

omit [MeasurableSpace X] [CompleteSpace H] in
theorem indicator_operator_le {f : X → HermitianTC H} (hf : ∀ x, Positive (f x))
    (A : Set X) (x : X) : operator (A.indicator f x) ≤ operator (f x) := by
  classical
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx, le_refl]
  · simpa only [Set.indicator_of_notMem hx, map_zero] using
      (nonneg_iff_isPositive _).mpr (hf x)

end Indicator

theorem acceptedWitness_fiber_integrable (n : ℕ) (hn : 0 < n)
    {A : Set (Records n)} (hA : MeasurableSet A)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
    (F : CanonicalCopy n →L[ℂ] CanonicalCopy n)
    (G : Outcome n → CanonicalCopy n →L[ℂ] CanonicalCopy n) (y : Outcome n) :
    Integrable (fun x => acceptedWitness n A Λ F G (x,y)) volume := by
  exact (fullWitness_fiber_integrable n hn Λ hΛ F G y).indicator
    (hA.preimage (measurable_id.prodMk measurable_const))

end CVQKD.Parallel.ClippingAssembly


