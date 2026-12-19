-- Prove2me | Definitions.hex_d7.hex_bb.Def_CVQKD_Parallel_SourceReplacement_Coordinates
-- name    : CVQKD_Parallel_SourceReplacement_Coordinates
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:37.698568+00:00
-- url     : https://prove2.me/theorems/d7bb51d9-aa09-5751-942b-3293ba8e0276
-- title:
--   CVQKD Gaussian definitions for Parallel / SourceReplacement / Coordinates
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.SourceReplacement.Coordinates` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Equality of complete classical/Eve outputs when PM is sampled in its native modulation coordinates, including arbitrary common measurable event processing. Specifically, it provides `recordPreparation`, `recordPreparation_apply`, `recordPreparation_symm_apply` (3 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.SourceReplacement.Coordinates` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/SourceReplacement/Coordinates.lean#L14-L23

import Definitions.hex_62.hex_68.Def_CVQKD_Heterodyne_Density
import Definitions.hex_24.hex_18.Def_CVQKD_Heterodyne_Density_GaussExt
import Definitions.hex_42.hex_ba.Def_CVQKD_Parallel_SourceReplacement_Law
import Definitions.hex_27.hex_78.Def_CVQKD_Parallel_SourceReplacement_Law_GaussExt
import Definitions.hex_95.hex_0a.Def_CVQKD_Parallel_SourceReplacement_Regrouping
import Definitions.hex_7d.hex_7e.Def_CVQKD_Parallel_SourceReplacement_Regrouping_GaussExt
import Definitions.hex_27.hex_46.Def_CVQKD_Parallel_SourceReplacement_Vector
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Equality of complete classical/Eve outputs when PM is sampled in its native
modulation coordinates, including arbitrary common measurable event processing. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory TopologicalSpace
namespace CVQKD.Parallel.SourceReplacement
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

/-- Change Alice's coordinate from X to modulation M, retaining Bob's Y. -/
def recordPreparation (n : ℕ) (p : Parameter) :
    (Outcome n × Outcome n) ≃ᵐ (Outcome n × Outcome n) :=
  (preparationMeasurableEquiv n p).prodCongr (MeasurableEquiv.refl _)

@[simp] theorem recordPreparation_apply (n : ℕ) (p : Parameter) (z : Outcome n × Outcome n) :
    recordPreparation n p z = (preparation n p z.1, z.2) := rfl

@[simp] theorem recordPreparation_symm_apply (n : ℕ) (p : Parameter) (z : Outcome n × Outcome n) :
    (recordPreparation n p).symm z = ((p.val : ℂ)⁻¹ • conjugateRecord n z.1, z.2) := rfl

end CVQKD.Parallel.SourceReplacement


