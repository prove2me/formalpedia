-- Prove2me | Definitions.hex_4e.hex_0b.Def_CVQKD_Components_ClassicalGaussian_GaussExt
-- name    : CVQKD_Components_ClassicalGaussian_GaussExt
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:42.673597+00:00
-- url     : https://prove2.me/theorems/4e0be919-95f8-5fc3-9e36-44e7a9260b07
-- title:
--   CVQKD Gaussian definitions for Components / ClassicalGaussian (Gaussian extension)
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Components.ClassicalGaussian` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. It extends the already-published shared definition bundle `Definitions.Def_CVQKD_Components_ClassicalGaussian` with the additional declarations required specifically by the Gaussian-modulation proof. Normalization and literal coordinate products for the proposed classical density. The actual occupation-space density identity is proved separately. Specifically, it provides `classicalDensity_positive` (1 declaration in total).
--
--   Mathematically, these definitions belong to the optical kernel, conditional/unconditional spectrum, and Gaussian coordinate decompositions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.ClassicalGaussian` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Components/ClassicalGaussian.lean#L37-L42

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_5f.hex_b8.Def_CVQKD_Components_ParameterBounds_GaussExt
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Normalization and literal coordinate products for the proposed classical
density. The actual occupation-space density identity is proved separately. -/
noncomputable section
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem classicalDensity_positive (n : ℕ) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (z : Records n) :
    0 < classicalDensity n Λ z :=
  mul_pos (gaussianDensity_strictPositive n
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) z.2)
    (gaussianDensity_strictPositive n (schurVariance_pos Λ hΛ) _)

end CVQKD.Components


