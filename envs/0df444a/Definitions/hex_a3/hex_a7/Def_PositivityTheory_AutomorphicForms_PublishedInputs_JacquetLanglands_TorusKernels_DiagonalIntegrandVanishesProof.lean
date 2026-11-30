-- Prove2me | Definitions.hex_a3.hex_a7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalIntegrandVanishesProof
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalIntegrandVanishesProof
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T10:56:23.291492+00:00
-- url     : https://prove2.me/theorems/a3a70e1b-7e16-4742-a087-823a3897819d
-- title:
--   Diagonal Integrand Vanishes Proof
-- statement:
--   Definitions and structural lemmas for Diagonal Integrand Vanishes Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalIntegrandVanishesProof.lean

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ComplexConjugate
namespace UpperTheory.Esk.DiagonalIntegrandLemmas
def D (A s : ℝ) : ℝ → ℂ := fun x => (A : ℂ) * x + (s : ℂ) * Complex.I
end UpperTheory.Esk.DiagonalIntegrandLemmas
open UpperTheory.Esk UpperTheory.Esk.DiagonalIntegrandLemmas


