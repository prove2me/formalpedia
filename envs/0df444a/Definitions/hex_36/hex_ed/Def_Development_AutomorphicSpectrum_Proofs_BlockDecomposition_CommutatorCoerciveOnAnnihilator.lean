-- Prove2me | Definitions.hex_36.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutatorCoerciveOnAnnihilator
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutatorCoerciveOnAnnihilator
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T08:26:19.716139+00:00
-- url     : https://prove2.me/theorems/36edf16f-6ed7-513f-a39a-808a6d22eef5
-- title:
--   Commutator Coercive On Annihilator
-- statement:
--   Definitions and structural lemmas for Commutator Coercive On Annihilator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CommutatorCoerciveOnAnnihilator.lean

import Mathlib
import Definitions.hex_03.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_EmbeddedFrames_PfD
import Definitions.hex_83.hex_17.Def_Formalism_RealPlaceAnalysis_Complexify
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Matrix PositivityTheory.RgHe.Frame
namespace GlobalTheory.CompanionTheory.RgHeFrame
attribute [local instance] Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
end GlobalTheory.CompanionTheory.RgHeFrame


