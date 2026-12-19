-- Prove2me | Definitions.hex_5f.hex_b8.Def_CVQKD_Components_ParameterBounds_GaussExt
-- name    : CVQKD_Components_ParameterBounds_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:19.470743+00:00
-- url     : https://prove2.me/theorems/5fb87247-43ff-5601-8334-ec01ad6a26b9
-- title:
--   CVQKD Gaussian definitions for Components / ParameterBounds (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Components.ParameterBounds` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Components_ParameterBounds` with the additional declarations required specifically by the Gaussian-modulation proof. Exact scalar physicality and finite-domain bounds for the fixed parameter expressions. Identification with actual moments or operator spectra is separate. Specifically, it provides `symplecticConditional_eq_schur`, `symplecticConditional_one_le` (2 declarations in total).
--
--   Mathematically, these definitions belong to the optical kernel, conditional/unconditional spectrum, and Gaussian coordinate decompositions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.ParameterBounds` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Components/ParameterBounds.lean#L84-L96

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
import Definitions.hex_a2.hex_68.Def_CVQKD_Components_Parameters_GaussExt
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_4a.hex_bf.Def_CVQKD_Operator_Definitions_GaussExt

/-! Exact scalar physicality and finite-domain bounds for the fixed parameter
expressions. Identification with actual moments or operator spectra is separate. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
open Matrix
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Resolution CVQKD.Operator

theorem symplecticConditional_eq_schur (Λ : ParameterMatrix) :
    symplecticConditional Λ =
      2 * (aliceVariance Λ - ‖recordedCorrelation Λ‖ ^ 2 / bobVariance Λ) - 1 := by
  unfold symplecticConditional quantumA quantumB correlationAmplitude
  rw [sub_add_cancel]
  ring

theorem symplecticConditional_one_le (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    1 ≤ symplecticConditional Λ := by
  rw [symplecticConditional_eq_schur]
  have h := schurVariance_one_le Λ hΛ
  linarith

end CVQKD.Components


