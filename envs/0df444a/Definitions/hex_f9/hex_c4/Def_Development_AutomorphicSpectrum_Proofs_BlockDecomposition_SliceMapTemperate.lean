-- Prove2me | Definitions.hex_f9.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SliceMapTemperate
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SliceMapTemperate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:48.359764+00:00
-- url     : https://prove2.me/theorems/f9c44cb1-39ea-550b-8d19-ded9421e123f
-- title:
--   Slice Map Temperate
-- statement:
--   Definitions and structural lemmas for Slice Map Temperate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SliceMapTemperate.lean

import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
namespace GlobalTheory.CompanionTheory.SchwartzSlice
open Ad3.K.LC Ad3.K.LC.C
noncomputable def sliceMap (X : M23) : (Fin 2 → ℂ) → M23 × (Fin 2 → ℂ) := fun q => (X, q)
end GlobalTheory.CompanionTheory.SchwartzSlice


