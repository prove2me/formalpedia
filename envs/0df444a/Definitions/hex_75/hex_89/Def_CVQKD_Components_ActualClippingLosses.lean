-- Prove2me | Definitions.hex_75.hex_89.Def_CVQKD_Components_ActualClippingLosses
-- name    : CVQKD_Components_ActualClippingLosses
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:15:43.612928+00:00
-- url     : https://prove2.me/theorems/75892fcb-f72c-52ae-a059-ff06fd1de089
-- title:
--   CVQKD Gaussian definitions for Components / ActualClippingLosses
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Components.ActualClippingLosses` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. Both loss identities for each literal finite-copy operator. The actual spectral resolutions are proved inputs, not hypotheses of these endpoints. Specifically, it provides `bobConditional_clippingLosses`, `eveMarginal_clippingLosses`, `canonicalCopy_nontrivial` (3 declarations in total).
--
--   Mathematically, these definitions belong to the optical kernel, conditional/unconditional spectrum, and Gaussian coordinate decompositions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.ActualClippingLosses` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Components/ActualClippingLosses.lean#L13-L44

import Definitions.hex_36.hex_79.Def_CVQKD_Components_ActualABNormalForm
import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_6f.hex_9e.Def_CVQKD_Components_BobLaw_GaussExt
import Definitions.hex_08.hex_c0.Def_CVQKD_Components_ClippingSpectralLosses
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_99.hex_f2.Def_CVQKD_Components_FiniteCopySpectra_GaussExt
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

/-! Both loss identities for each literal finite-copy operator. The actual
spectral resolutions are proved inputs, not hypotheses of these endpoints. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

 theorem canonicalCopy_nontrivial (n : ℕ) : Nontrivial (CanonicalCopy n) := by
  refine ⟨⟨occupationKet (0 : Occupation (ABModes n)), 0, ?_⟩⟩
  intro hz
  have h := occupationKet_norm_sq (0 : Occupation (ABModes n))
  rw [hz] at h
  norm_num at h

theorem eveMarginal_clippingLosses (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    ClippingLossPair (eveMarginal n Λ) (finiteUnconditionalWeight n Λ) := by
  let := canonicalCopy_nontrivial n
  have h := eveMarginal_positive_spectralResolution n hn Λ hΛ
  dsimp only at h
  have hD := spectralDiscriminant_normSq Λ
  unfold quantumA quantumB at hD
  rw [hD] at h
  obtain ⟨_, _, _, _, e, hon, he, hs, _⟩ := h
  exact clippingLossPair_of_positive_spectralResolution (eveMarginal n Λ)
    (eveMarginal_positive n hn Λ hΛ) (eveMarginal_trace n hn Λ hΛ)
    (finiteUnconditionalWeight n Λ) (finiteUnconditionalWeight_nonneg n Λ hΛ) e hon he hs

theorem bobConditional_clippingLosses (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome n) :
    ClippingLossPair (bobConditional n Λ y) (finiteConditionalWeight n Λ) := by
  let := canonicalCopy_nontrivial n
  have h := bobConditional_positive_spectralResolution n hn Λ hΛ y
  dsimp only at h
  rw [Complex.normSq_eq_norm_sq] at h
  obtain ⟨_, _, e, hon, he, hs, _⟩ := h
  exact clippingLossPair_of_positive_spectralResolution (bobConditional n Λ y)
    (bobConditional_positive n hn Λ hΛ y) (bobConditional_trace n hn Λ hΛ y)
    (finiteConditionalWeight n Λ) (finiteConditionalWeight_nonneg n Λ hΛ) e hon he hs

end CVQKD.Components


