-- Prove2me | Definitions.hex_8a.hex_c7.Def_CVQKD_Parallel_ClippingAssembly_JointFields
-- name    : CVQKD_Parallel_ClippingAssembly_JointFields
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:16:40.184664+00:00
-- url     : https://prove2.me/theorems/8ac7e9fb-427a-5d5f-a50d-ab32fcca1c08
-- title:
--   CVQKD Gaussian definitions for Parallel / ClippingAssembly / JointFields
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.ClippingAssembly.JointFields` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Joint trace-norm regularity for the full retained witness and its reference. Only the original parameter and record measures are used. Specifically, it provides `bobField_lift_measurable` (1 declaration in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.ClippingAssembly.JointFields` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/ClippingAssembly/JointFields.lean#L18-L25

import Definitions.hex_3e.hex_1a.Def_CVQKD_Parallel_ClippingAssembly_Acceptance

/-! Joint trace-norm regularity for the full retained witness and its
reference. Only the original parameter and record measures are used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution
open MeasureTheory MeasureTheory.Measure Filter TopologicalSpace
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Operator CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry ContinuousLinearMap

section Lift
variable {P X Y V : Type*} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure P} {ν : Measure X} {κ : Measure Y} [SFinite μ] [SFinite ν] [SFinite κ]
  [TopologicalSpace V]

/-- Drop Alice only in the controlling filter field, while retaining Alice
in the witness domain. The product reordering is measure preserving. -/
theorem bobField_lift_measurable {f : P × Y → V}
    (hf : AEStronglyMeasurable f (μ.prod κ)) :
    AEStronglyMeasurable (fun p : P × (X × Y) => f (p.1,p.2.2)) (μ.prod (ν.prod κ)) := by
  have h := (measurePreserving_prodAssoc μ κ ν).symm.comp
    ((MeasurePreserving.id μ).prod (measurePreserving_swap (μ := ν) (ν := κ)))
  exact hf.comp_fst.comp_quasiMeasurePreserving h.quasiMeasurePreserving

end Lift

end CVQKD.Parallel.ClippingAssembly


