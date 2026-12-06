-- Prove2me | Definitions.hex_04.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCentralizerUnitaryIffStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCentralizerUnitaryIffStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:54:37.930347+00:00
-- url     : https://prove2.me/theorems/048f8678-5f32-555d-b969-1565ae12c9ee
-- title:
--   Twisted Centralizer Unitary Iff Statement
-- statement:
--   Definitions and structural lemmas for Twisted Centralizer Unitary Iff Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwistedCentralizerUnitaryIffStatement.lean

import Mathlib
import Definitions.hex_8e.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedCentralizerUnitaryIff
import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical
open scoped ComplexOrder


