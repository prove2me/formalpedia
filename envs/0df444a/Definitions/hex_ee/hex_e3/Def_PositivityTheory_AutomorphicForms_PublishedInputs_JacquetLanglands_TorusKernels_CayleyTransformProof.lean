-- Prove2me | Definitions.hex_ee.hex_e3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_CayleyTransformProof
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_CayleyTransformProof
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:57:00.456051+00:00
-- url     : https://prove2.me/theorems/eee32fb0-c5b8-40c2-886f-5edb1a85decf
-- title:
--   Cayley Transform Proof
-- statement:
--   Definitions and structural lemmas for Cayley Transform Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/CayleyTransformProof.lean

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
open MeasureTheory Set Complex Metric
open scoped ComplexConjugate Real
namespace UpperTheory.Esk.CayleyTransform
def cay (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)
end UpperTheory.Esk.CayleyTransform


