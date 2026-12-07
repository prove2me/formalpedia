-- Prove2me | Definitions.hex_77.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceDegreeOneEmbedding
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitPlaceDegreeOneEmbedding
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:21:12.034008+00:00
-- url     : https://prove2.me/theorems/77d6e850-6d6f-5b64-9cd5-34d63906258a
-- title:
--   Split Place Degree One Embedding
-- statement:
--   Definitions and structural lemmas for Split Place Degree One Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitPlaceDegreeOneEmbedding.lean

import Mathlib
import Definitions.hex_7b.hex_f0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_GENSL
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Definitions.hex_99.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LFunctionEquationGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Global.AdicLiesOver Matrix
open scoped NumberField.AdeleRing ValuativeRel
namespace GlobalTheory.CompanionTheory.SplitLift
end GlobalTheory.CompanionTheory.SplitLift


