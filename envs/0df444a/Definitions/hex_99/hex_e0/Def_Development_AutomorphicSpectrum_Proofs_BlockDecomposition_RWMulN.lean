-- Prove2me | Definitions.hex_99.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWMulN
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWMulN
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:46.288271+00:00
-- url     : https://prove2.me/theorems/99e0438c-6ad6-5d91-a7ab-6c585dba1e2f
-- title:
--   RWMul N
-- statement:
--   Definitions and structural lemmas for RWMul N, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RWMulN.lean

import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.GL2LocalData.WRepNProof
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
variable {E : Type} [Field E] [TopologicalSpace E] [MeasurableSpace E] [Algebra F E]
end GlobalTheory.CompanionTheory.GL2LocalData.WRepNProof


