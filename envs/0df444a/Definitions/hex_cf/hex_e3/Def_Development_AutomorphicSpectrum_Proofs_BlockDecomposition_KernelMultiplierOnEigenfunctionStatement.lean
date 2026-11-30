-- Prove2me | Definitions.hex_cf.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelMultiplierOnEigenfunctionStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelMultiplierOnEigenfunctionStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:30:27.073758+00:00
-- url     : https://prove2.me/theorems/cfe3a0c8-fcae-53a1-b6c9-6cb3a6cf3dfe
-- title:
--   Kernel Multiplier On Eigenfunction Statement
-- statement:
--   Definitions and structural lemmas for Kernel Multiplier On Eigenfunction Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelMultiplierOnEigenfunctionStatement.lean

import Mathlib
import Definitions.hex_ca.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelMultiplierOnEigenfunction
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace


