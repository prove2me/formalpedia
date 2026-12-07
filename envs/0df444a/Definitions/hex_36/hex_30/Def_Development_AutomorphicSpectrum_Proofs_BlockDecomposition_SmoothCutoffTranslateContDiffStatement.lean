-- Prove2me | Definitions.hex_36.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCutoffTranslateContDiffStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCutoffTranslateContDiffStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T21:22:21.126095+00:00
-- url     : https://prove2.me/theorems/36305307-74d8-5686-80e4-8857eb3119b9
-- title:
--   Smooth Cutoff Translate Cont Diff Statement
-- statement:
--   Definitions and structural lemmas for Smooth Cutoff Translate Cont Diff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothCutoffTranslateContDiffStatement.lean

import Mathlib
import Definitions.hex_11.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCutoffTranslateContDiff
import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows PositivityTheory.AdelicQuotientData GroundTheory.Automorphic.FourierWhittaker GlobalTheory.CompanionTheory.CutOff
open scoped ContDiff


