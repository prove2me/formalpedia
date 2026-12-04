-- Prove2me | Definitions.hex_27.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWittComplementFrame
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsWittComplementFrame
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T18:49:22.961344+00:00
-- url     : https://prove2.me/theorems/276278f0-1d6c-5d6a-a488-037b800378b6
-- title:
--   Exists Witt Complement Frame
-- statement:
--   Definitions and structural lemmas for Exists Witt Complement Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsWittComplementFrame.lean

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


