-- Prove2me | Definitions.hex_59.hex_0b.Def_CVQKD_Amplitude_ClippingEstimate
-- name    : CVQKD_Amplitude_ClippingEstimate
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:21:09.458522+00:00
-- url     : https://prove2.me/theorems/590bc512-d151-5d89-9487-99a2105d647a
-- title:
--   CVQKD Gaussian definitions for Amplitude / ClippingEstimate
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Amplitude.ClippingEstimate` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The two actual spectral losses control squared amplitude error directly. The filters are used in their prescribed order, without commutativity. Specifically, it provides `indicator_sq_error_integral_le` (1 declaration in total).
--
--   Mathematically, these definitions belong to the Gaussian pointwise amplitude certificates and Gaussian-frame constructions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Amplitude.ClippingEstimate` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/ClippingEstimate.lean#L34-L48

import Definitions.hex_af.hex_8c.Def_CVQKD_Amplitude_ClippingFields
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo

/-! The two actual spectral losses control squared amplitude error directly.
The filters are used in their prescribed order, without commutativity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder Classical CVQKD.Resolution
namespace CVQKD.Amplitude
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.VirtualSymmetry CVQKD.Fock CVQKD.Purification CVQKD.Resolution CVQKD.Operator CVQKD.Integration CVQKD.Parallel.ClippingAssembly CVQKD.Parallel.Probability

section General
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [MeasurableSpace X] {μ : Measure X}

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
theorem indicator_sq_error_integral_le {A : Set X} (hA : MeasurableSet A)
    {v w : X → H} (hv : MemLp v 2 μ) (hw : MemLp w 2 μ) :
    (∫ x, ‖A.indicator v x - A.indicator w x‖ ^ 2 ∂μ) ≤
      ∫ x, ‖v x - w x‖ ^ 2 ∂μ := by
  apply integral_mono
    ((memLp_two_iff_integrable_sq_norm ((hv.indicator hA).sub (hw.indicator hA)).1).mp
      ((hv.indicator hA).sub (hw.indicator hA)))
    ((memLp_two_iff_integrable_sq_norm (hv.sub hw).1).mp (hv.sub hw))
  intro x
  simp only [Pi.sub_apply]
  by_cases hx : x ∈ A
  · simp only [Set.indicator_of_mem hx, le_refl]
  · simp only [Set.indicator_of_notMem hx, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _

end General

end CVQKD.Amplitude


