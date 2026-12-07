-- Prove2me | Definitions.hex_8f.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportEtaOf
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportEtaOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:50:01.280484+00:00
-- url     : https://prove2.me/theorems/8fdc0a05-44e9-5b72-8c13-6f90bd3e57b8
-- title:
--   Has Compact Support Eta Of
-- statement:
--   Definitions and structural lemmas for Has Compact Support Eta Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasCompactSupportEtaOf.lean

import Definitions.hex_91.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LastRowMulRowGLInv
import Definitions.hex_2f.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteAdelicLatticeOpenCompactStatement
import Definitions.hex_a2.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorAdelicLatticeCompactStatement
import Definitions.hex_dd.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoxFourierIntegralBoundStatement
import Definitions.hex_fb.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicVectorIntegralProductStatement
import Definitions.hex_57.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteVectorMeasureIsAddHaarStatement
import Definitions.hex_bd.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanCharacterRealPairingStatement
import Definitions.hex_36.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCutoffTranslateContDiffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows PositivityTheory.AdelicQuotientData GroundTheory.Automorphic.FourierWhittaker
open scoped ContDiff
namespace GlobalTheory.CompanionTheory.CutOff
section Gen
variable {R : Type} [CommRing R] {k : ℕ}
end Gen
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
end GlobalTheory.CompanionTheory.CutOff
namespace GlobalTheory.CompanionTheory.CutOff
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
end GlobalTheory.CompanionTheory.CutOff
end


