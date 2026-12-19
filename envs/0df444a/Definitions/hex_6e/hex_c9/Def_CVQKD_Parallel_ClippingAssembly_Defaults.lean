-- Prove2me | Definitions.hex_6e.hex_c9.Def_CVQKD_Parallel_ClippingAssembly_Defaults
-- name    : CVQKD_Parallel_ClippingAssembly_Defaults
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:18:28.252995+00:00
-- url     : https://prove2.me/theorems/6ec98df3-a5c7-5eb8-bd34-66e49cd9d59d
-- title:
--   CVQKD Gaussian definitions for Parallel / ClippingAssembly / Defaults
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Parallel.ClippingAssembly.Defaults` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Explicit measurable defaults: zero full witness and a fixed normalized vacuum reference outside the admissible component/threshold domain. The default construction is regular for arbitrary measurable threshold fields. Specifically, it provides `clippingAdmissible`, `clippingAdmissible_measurable` (2 declarations in total).
--
--   Mathematically, these definitions belong to the parallel clipping assembly, confidence bounds, reconciliation, and leftover hashing layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Parallel.ClippingAssembly.Defaults` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/ClippingAssembly/Defaults.lean#L14-L42

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_08.hex_99.Def_CVQKD_Parallel_ClippingAssembly_ActualClipping
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

/-! Explicit measurable defaults: zero full witness and a fixed normalized
vacuum reference outside the admissible component/threshold domain. The
default construction is regular for arbitrary measurable threshold fields. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder CVQKD.Resolution Classical
open MeasureTheory MeasureTheory.Measure Filter
namespace CVQKD.Parallel.ClippingAssembly
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Components CVQKD.Operator CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Resolution ContinuousLinearMap

/-- Exact validity domain for the literal clipping formulas. -/
def clippingAdmissible (Λ : ParameterMatrix) (α β : ℝ) : Prop :=
  Λ ∈ matrixBall ∧ 0 < α ∧ α ≤ 1 ∧ 0 < β

theorem clippingAdmissible_measurable {α β : ParameterMatrix → ℝ}
    (ha : Measurable α) (hb : Measurable β) :
    MeasurableSet {Λ | clippingAdmissible Λ (α Λ) (β Λ)} :=
  measurableSet_matrixBall.inter ((measurableSet_lt measurable_const ha).inter
    ((measurableSet_le ha measurable_const).inter (measurableSet_lt measurable_const hb)))

end CVQKD.Parallel.ClippingAssembly


