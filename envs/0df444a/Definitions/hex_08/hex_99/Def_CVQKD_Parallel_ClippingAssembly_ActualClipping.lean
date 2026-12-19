-- Prove2me | Definitions.hex_08.hex_99.Def_CVQKD_Parallel_ClippingAssembly_ActualClipping
-- name    : CVQKD_Parallel_ClippingAssembly_ActualClipping
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:17:29.488485+00:00
-- url     : https://prove2.me/theorems/0899746a-2f8f-5eca-956e-c21d70c17acb
-- title:
--   CVQKD Gaussian definitions for Parallel / ClippingAssembly / ActualClipping
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.ClippingAssembly.ActualClipping` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Continuous clipping on the existing actual Gaussian component fields. The only quantitative hypotheses in the component endpoint are the two actual loss bounds. No canonical filter API or spectral loss expansion is introduced here. Specifically, it provides `continuousClippingWitness` (1 declaration in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.ClippingAssembly.ActualClipping` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/ClippingAssembly/ActualClipping.lean#L15-L20

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_3e.hex_1a.Def_CVQKD_Parallel_ClippingAssembly_Acceptance
import Definitions.hex_1c.hex_e8.Def_CVQKD_Parallel_ClippingAssembly_CFCFields
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Continuous clipping on the existing actual Gaussian component fields.
The only quantitative hypotheses in the component endpoint are the two
actual loss bounds. No canonical filter API or spectral loss expansion is
introduced here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution
open MeasureTheory MeasureTheory.Measure Filter
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Operator CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry ContinuousLinearMap

/-- The accepted full-record witness, using the literal CFC expressions. -/
def continuousClippingWitness (n : ℕ) (A : Set (Records n)) (Λ : ParameterMatrix)
    (α β : ℝ) : Records n → HermitianTC (CanonicalCopy n) :=
  acceptedWitness n A Λ
    (cfc (fun x : ℝ => Real.sqrt (min 1 (x / α))) (operator (eveMarginal n Λ)))
    (fun y => cfc (fun x : ℝ => Real.sqrt (β / max β x)) (operator (bobConditional n Λ y)))

end CVQKD.Parallel.ClippingAssembly


