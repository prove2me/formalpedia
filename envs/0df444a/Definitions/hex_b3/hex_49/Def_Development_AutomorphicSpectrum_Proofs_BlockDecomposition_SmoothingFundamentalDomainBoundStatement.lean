-- Prove2me | Definitions.hex_b3.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothingFundamentalDomainBoundStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothingFundamentalDomainBoundStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T21:27:30.35675+00:00
-- url     : https://prove2.me/theorems/b3498d53-21b3-5f3b-a2f6-4effdee59967
-- title:
--   Smoothing Fundamental Domain Bound Statement
-- statement:
--   Definitions and structural lemmas for Smoothing Fundamental Domain Bound Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SmoothingFundamentalDomainBoundStatement.lean

import Mathlib
import Definitions.hex_f9.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothingFundamentalDomainBound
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


