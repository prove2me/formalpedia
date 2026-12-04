-- Prove2me | Definitions.hex_d1.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousArchimedeanSmoothingStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousArchimedeanSmoothingStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:19:51.295369+00:00
-- url     : https://prove2.me/theorems/d16696dc-04a3-5d01-a2e0-85335eacb396
-- title:
--   Continuous Archimedean Smoothing Statement
-- statement:
--   Definitions and structural lemmas for Continuous Archimedean Smoothing Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousArchimedeanSmoothingStatement.lean

import Mathlib
import Definitions.hex_c0.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousArchimedeanSmoothing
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


