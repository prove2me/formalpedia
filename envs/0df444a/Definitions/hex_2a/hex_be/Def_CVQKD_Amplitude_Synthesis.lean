-- Prove2me | Definitions.hex_2a.hex_be.Def_CVQKD_Amplitude_Synthesis
-- name    : CVQKD_Amplitude_Synthesis
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:35.3157+00:00
-- url     : https://prove2.me/theorems/2abecd56-c4e1-5a89-9930-6da11adc4a9c
-- title:
--   CVQKD Gaussian definitions for Amplitude / Synthesis
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Amplitude.Synthesis` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Coherent synthesis of explicitly aligned Hilbert fields. The common exceptional set consists of square-integrable fibers; operator order is then proved for every vector on each such fiber. Specifically, it provides `integrable_coefficient_smul`, `memLp_fiber_right`, `synthesis` (3 declarations in total).
--
--   Mathematically, these definitions belong to the Gaussian pointwise amplitude certificates and Gaussian-frame constructions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Amplitude.Synthesis` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/Synthesis.lean#L18-L53

import Definitions.hex_ef.hex_b6.Def_CVQKD_Amplitude_Fields
import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral

/-! Coherent synthesis of explicitly aligned Hilbert fields. The common
exceptional set consists of square-integrable fibers; operator order is then
proved for every vector on each such fiber. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder
namespace CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {H X Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

omit [CompleteSpace H] in
theorem integrable_coefficient_smul {a : X → ℂ} {f : X → H}
    (ha : MemLp a 2 μ) (hf : MemLp f 2 μ) :
    Integrable (fun x => a x • f x) μ := by
  apply (ha.norm.integrable_mul hf.norm).mono' (ha.1.smul hf.1)
  exact Eventually.of_forall (fun x => (norm_smul (a x) (f x)).le)

def synthesis (a : X → ℂ) (f : X × Y → H) (μ : Measure X) (y : Y) : H :=
  ∫ x, a x • f (x,y) ∂μ

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem memLp_fiber_right [SFinite μ] [SFinite ν] {f : X × Y → H}
    (hf : MemLp f 2 (μ.prod ν)) : ∀ᵐ y ∂ν, MemLp (fun x => f (x,y)) 2 μ := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.1).mp hf
  filter_upwards [hf.1.prodMk_right, hi.prod_left_ae] with y hm hi
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hi

end CVQKD.Amplitude


