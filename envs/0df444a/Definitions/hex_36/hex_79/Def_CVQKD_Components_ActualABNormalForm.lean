-- Prove2me | Definitions.hex_36.hex_79.Def_CVQKD_Components_ActualABNormalForm
-- name    : CVQKD_Components_ActualABNormalForm
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:12:57.984334+00:00
-- url     : https://prove2.me/theorems/36790091-5a2b-5191-8772-986dbf773602
-- title:
--   CVQKD Gaussian definitions for Components / ActualABNormalForm
-- statement:
--   This definition module provides the Lean 4 structures, constants, and structural APIs from `CVQKD.Components.ActualABNormalForm` within *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*. The actual full honest AB marginal equals the prescribed squeezed thermal operator. Equality is obtained from every off-diagonal coherent matrix element. Specifically, it provides `oneCopyAB_norm_sq_coordinates`, `spectralDiscriminant_normSq` (2 declarations in total).
--
--   Mathematically, these definitions belong to the optical kernel, conditional/unconditional spectrum, and Gaussian coordinate decompositions layer of the finite-key Gaussian-modulated CVQKD security proof without active symmetrisation, supplying reusable interfaces imported by downstream lemmas and the main composable security theorems `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid`.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Components.ActualABNormalForm` in `aleverrier/cvqkd` (commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Components/ActualABNormalForm.lean#L14-L63

import Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_f6.hex_bb.Def_CVQKD_Components_Parameters
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction

/-! The actual full honest AB marginal equals the prescribed squeezed thermal
operator. Equality is obtained from every off-diagonal coherent matrix element. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem oneCopyAB_norm_sq_coordinates (α : Amplitudes (ABModes 1)) :
    ‖α‖ ^ 2 = ‖α (0,0)‖ ^ 2 + ‖α (0,1)‖ ^ 2 := by
  simpa only [twoModeAmplitude_eq] using twoModeAmplitude_norm_sq (α (0,0), α (0,1))

theorem spectralDiscriminant_normSq (Λ : ParameterMatrix) :
    Real.sqrt ((quantumA Λ + quantumB Λ) ^ 2 - 16 * Complex.normSq (recordedCorrelation Λ)) =
      spectralDiscriminant Λ := by
  rw [Complex.normSq_eq_norm_sq, spectralDiscriminant]
  congr 1
  unfold correlationAmplitude
  ring

namespace LocalInst_CVQKD_Components_ActualABNormalForm
scoped instance : MeasurableSpace (Occupation (ABModes 1)) := ⊤
end LocalInst_CVQKD_Components_ActualABNormalForm
open scoped LocalInst_CVQKD_Components_ActualABNormalForm

end CVQKD.Components


