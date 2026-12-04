-- Prove2me | Definitions.hex_14.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicArchimedeanStabilizes
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MinimalParabolicArchimedeanStabilizes
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T18:50:14.355171+00:00
-- url     : https://prove2.me/theorems/1453076d-bc8b-54fb-bd18-27a50ae97ea3
-- title:
--   Minimal Parabolic Archimedean Stabilizes
-- statement:
--   Definitions and structural lemmas for Minimal Parabolic Archimedean Stabilizes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MinimalParabolicArchimedeanStabilizes.lean

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
namespace GlobalTheory.CompanionTheory.CFin
end GlobalTheory.CompanionTheory.CFin
end


