-- Prove2me | Definitions.hex_72.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSmoothness
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:41.224936+00:00
-- url     : https://prove2.me/theorems/721d9995-1fad-5251-aa64-fb278a431ba0
-- title:
--   Whittaker Smoothness
-- statement:
--   Definitions and structural lemmas for Whittaker Smoothness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerSmoothness.lean

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_3c.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothOfTranslationLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.WhittakerSmooth
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
end GlobalTheory.CompanionTheory.WhittakerSmooth


