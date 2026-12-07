-- Prove2me | Definitions.hex_a6.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactHeightLowerBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactHeightLowerBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:27:27.268222+00:00
-- url     : https://prove2.me/theorems/a65d7c92-10a7-5975-a3c6-82336eb17347
-- title:
--   Compact Height Lower Bound
-- statement:
--   Definitions and structural lemmas for Compact Height Lower Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactHeightLowerBound.lean

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_3c.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZeroMemBoxF
import Definitions.hex_0c.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CvecSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Simple
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.CompanionTheory.RedCov.Simple
end GlobalTheory.CompanionTheory.RedCov.Simple
end


