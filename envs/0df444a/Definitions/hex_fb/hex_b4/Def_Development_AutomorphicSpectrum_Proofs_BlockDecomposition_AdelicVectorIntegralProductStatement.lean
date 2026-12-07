-- Prove2me | Definitions.hex_fb.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicVectorIntegralProductStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicVectorIntegralProductStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T21:23:43.937703+00:00
-- url     : https://prove2.me/theorems/fbb4286b-7911-5301-8cb4-dea6382cee28
-- title:
--   Adelic Vector Integral Product Statement
-- statement:
--   Definitions and structural lemmas for Adelic Vector Integral Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicVectorIntegralProductStatement.lean

import Mathlib
import Definitions.hex_27.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicVectorIntegralProduct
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


