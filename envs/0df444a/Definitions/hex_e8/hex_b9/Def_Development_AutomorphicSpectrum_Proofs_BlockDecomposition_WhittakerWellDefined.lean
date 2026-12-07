-- Prove2me | Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:58.928031+00:00
-- url     : https://prove2.me/theorems/e8b99b8b-a4a4-53a3-9560-cb098abb9747
-- title:
--   Whittaker Well Defined
-- statement:
--   Definitions and structural lemmas for Whittaker Well Defined, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerWellDefined.lean

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.WhittakerTorus
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
end GlobalTheory.CompanionTheory.WhittakerTorus


