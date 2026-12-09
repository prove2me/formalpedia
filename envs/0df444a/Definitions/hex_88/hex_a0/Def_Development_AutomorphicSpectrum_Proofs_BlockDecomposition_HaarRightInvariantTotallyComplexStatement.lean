-- Prove2me | Definitions.hex_88.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarRightInvariantTotallyComplexStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarRightInvariantTotallyComplexStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T00:50:42.313928+00:00
-- url     : https://prove2.me/theorems/88a0e0e0-a956-5b91-be43-068bfba1024a
-- title:
--   Haar Right Invariant Totally Complex Statement
-- statement:
--   Definitions and structural lemmas for Haar Right Invariant Totally Complex Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarRightInvariantTotallyComplexStatement.lean

import Mathlib
import Definitions.hex_a2.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarRightInvariantTotallyComplex
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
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


