-- Prove2me | Definitions.hex_2d.hex_5d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UnipotentIntegrandVanishesProof
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_UnipotentIntegrandVanishesProof
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:20:54.645971+00:00
-- url     : https://prove2.me/theorems/2d5d49bd-43fb-5d67-bc62-5454c9741ce3
-- title:
--   Unipotent Integrand Vanishes Proof
-- statement:
--   Definitions and structural lemmas for Unipotent Integrand Vanishes Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/UnipotentIntegrandVanishesProof.lean

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_7c.hex_3f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_SigmaFiniteInverseAbsDensity
import Definitions.hex_d0.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HaarIcc
import Definitions.hex_f5.hex_0b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IntegralProdLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace UpperTheory.Esk.UnipotentIntegrandLemmas
def ptp (p : ℝ × Y1) : P := pt p.1 p.2.1 p.2.2
def large₂ {I : Type} [Fintype I] (y : I → Y1) : ℝ := ∑ v, Real.log |(y v).1|
end UpperTheory.Esk.UnipotentIntegrandLemmas


