-- Prove2me | Definitions.hex_b9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelEigenfunctionEquicontinuousStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelEigenfunctionEquicontinuousStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-09T18:59:24.047981+00:00
-- url     : https://prove2.me/theorems/b955d8ae-1aea-5b80-b90f-61210b2011e3
-- title:
--   Kernel Eigenfunction Equicontinuous Statement
-- statement:
--   Definitions and structural lemmas for Kernel Eigenfunction Equicontinuous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelEigenfunctionEquicontinuousStatement.lean

import Mathlib
import Definitions.hex_f8.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelEigenfunctionEquicontinuous
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_88.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarRightInvariantTotallyComplexStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm


