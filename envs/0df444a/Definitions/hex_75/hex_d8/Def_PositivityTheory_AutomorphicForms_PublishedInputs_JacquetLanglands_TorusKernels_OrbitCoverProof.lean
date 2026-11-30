-- Prove2me | Definitions.hex_75.hex_d8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_OrbitCoverProof
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_OrbitCoverProof
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:07:49.366338+00:00
-- url     : https://prove2.me/theorems/75d8d33d-dea4-4576-a41c-7e80399ed5dd
-- title:
--   Orbit Cover Proof
-- statement:
--   Definitions and structural lemmas for Orbit Cover Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/OrbitCoverProof.lean

import Mathlib
import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_4f.hex_7c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreBis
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
open scoped ENNReal NNReal
namespace UpperTheory.Esk.OrbitCoverLemmas
variable {G Y : Type} [Group G] [Countable G] [MeasurableSpace Y] [MulAction G Y]
end UpperTheory.Esk.OrbitCoverLemmas


