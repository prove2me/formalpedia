-- Prove2me | Definitions.hex_6f.hex_9e.Def_CVQKD_Components_BobLaw_GaussExt
-- name    : CVQKD_Components_BobLaw_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:07.014181+00:00
-- url     : https://prove2.me/theorems/6f9e9fe6-f39f-54c7-9ac5-c3320f268dd5
-- title:
--   CVQKD Gaussian definitions for Components / BobLaw (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Components.BobLaw` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Components_BobLaw` with the additional declarations required specifically by the Gaussian-modulation proof. Actual Bob-only marginal and normalized conditional Eve operators. Alice is integrated out before conditioning; no acceptance probability is divided out. Specifically, it provides `bobConditional_positive` (1 declaration in total).
--
--   Mathematically, these definitions belong to the optical kernel, conditional/unconditional spectrum, and Gaussian coordinate decompositions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.BobLaw` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Components/BobLaw.lean#L56-L60

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_4e.hex_0b.Def_CVQKD_Components_ClassicalGaussian_GaussExt
import Definitions.hex_1d.hex_86.Def_CVQKD_Components_ClassicalLaw
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_b7.hex_e1.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase
import Definitions.hex_a8.hex_bb.Def_CVQKD_VirtualSymmetry_CanonicalComparisonBase_GaussExt
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Actual Bob-only marginal and normalized conditional Eve operators. Alice
is integrated out before conditioning; no acceptance probability is divided out. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem bobConditional_positive (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    Positive (bobConditional n Λ y) :=
  (bobDensity_positive n hn Λ hΛ y).smul (inv_nonneg.mpr
    (gaussianDensity_nonneg n (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y))

end CVQKD.Components


