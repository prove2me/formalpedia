-- Prove2me | Definitions.hex_9a.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoxFourierIntegralBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoxFourierIntegralBound
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-07T21:00:43.07092+00:00
-- url     : https://prove2.me/theorems/9a84078e-846d-591a-9585-5a7dc0b0564b
-- title:
--   Box Fourier Integral Bound
-- statement:
--   Definitions and structural lemmas for Box Fourier Integral Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoxFourierIntegralBound.lean

import Mathlib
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
noncomputable section
namespace GlobalTheory.CompanionTheory.CutOff.FinFT
variable {E : Type} [Field E] [NumberField E] {k : ℕ}
variable [IsTotallyComplex E]
end GlobalTheory.CompanionTheory.CutOff.FinFT
end


