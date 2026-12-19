-- Prove2me | Definitions.hex_a2.hex_68.Def_CVQKD_Components_Parameters_GaussExt
-- name    : CVQKD_Components_Parameters_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:12:53.810754+00:00
-- url     : https://prove2.me/theorems/a268f00e-1e3c-5668-aa3f-f710764c97e0
-- title:
--   CVQKD Gaussian definitions for Components / Parameters (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Components.Parameters` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Components_Parameters` with the additional declarations required specifically by the Gaussian-modulation proof. Literal finite scalar expressions from the v0.4 covariance formula. Their interpretation as actual spectral parameters is a separate theorem. Specifically, it provides `symplecticConditional` (1 declaration in total).
--
--   Mathematically, these definitions belong to the optical kernel, conditional/unconditional spectrum, and Gaussian coordinate decompositions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.Parameters` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Components/Parameters.lean#L26-L28

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum

/-! Literal finite scalar expressions from the v0.4 covariance formula.
Their interpretation as actual spectral parameters is a separate theorem. -/
noncomputable section
namespace CVQKD.Components
open CVQKD.Fock

/-- Bob-conditioned scalar parameter before its operator identification. -/
def symplecticConditional (Λ : ParameterMatrix) : ℝ :=
  quantumA Λ - correlationAmplitude Λ ^ 2 / (quantumB Λ + 1)

end CVQKD.Components


