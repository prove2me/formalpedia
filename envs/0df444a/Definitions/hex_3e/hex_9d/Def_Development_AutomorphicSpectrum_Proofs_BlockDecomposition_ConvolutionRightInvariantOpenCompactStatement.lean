-- Prove2me | Definitions.hex_3e.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvolutionRightInvariantOpenCompactStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvolutionRightInvariantOpenCompactStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T17:11:41.220702+00:00
-- url     : https://prove2.me/theorems/3e9d6184-4bd8-543a-a3e4-82f514b2787e
-- title:
--   Convolution Right Invariant Open Compact Statement
-- statement:
--   Definitions and structural lemmas for Convolution Right Invariant Open Compact Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConvolutionRightInvariantOpenCompactStatement.lean

import Mathlib
import Definitions.hex_a4.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvolutionRightInvariantOpenCompact
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_48.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsTestZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CompanionTheory.SmoothRep
open scoped ContDiff


