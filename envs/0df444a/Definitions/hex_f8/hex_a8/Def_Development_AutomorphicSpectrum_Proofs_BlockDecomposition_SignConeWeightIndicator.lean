-- Prove2me | Definitions.hex_f8.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightIndicator
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightIndicator
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:21:14.710387+00:00
-- url     : https://prove2.me/theorems/f8a81609-c3dd-5e71-bc04-1b49a47e2a0e
-- title:
--   Sign Cone Weight Indicator
-- statement:
--   Definitions and structural lemmas for Sign Cone Weight Indicator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightIndicator.lean

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
namespace GlobalTheory.CompanionTheory.ChainInd
section Abstract
variable {V : Type} [Fintype V] [DecidableEq V]
end Abstract
section Signs
variable {m : ℕ}
end Signs
end GlobalTheory.CompanionTheory.ChainInd


