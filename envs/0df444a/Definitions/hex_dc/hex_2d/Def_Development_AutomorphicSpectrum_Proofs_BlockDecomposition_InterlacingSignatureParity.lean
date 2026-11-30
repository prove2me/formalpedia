-- Prove2me | Definitions.hex_dc.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterlacingSignatureParity
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterlacingSignatureParity
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:26:02.142128+00:00
-- url     : https://prove2.me/theorems/dc2ddfe0-61bc-54c1-8c10-51d7cc6e8306
-- title:
--   Interlacing Signature Parity
-- statement:
--   Definitions and structural lemmas for Interlacing Signature Parity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InterlacingSignatureParity.lean

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
namespace GlobalTheory.CompanionTheory.RgHeFrame.SignWord
variable {n : ℕ}
def sg (b : Bool) : ℤ := cond b 1 (-1)
end GlobalTheory.CompanionTheory.RgHeFrame.SignWord


