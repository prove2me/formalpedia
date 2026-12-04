-- Prove2me | Definitions.hex_3e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTorsionLatticeCompactStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTorsionLatticeCompactStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T19:05:29.546412+00:00
-- url     : https://prove2.me/theorems/3e390b87-da8d-5160-9506-7f577697f547
-- title:
--   Finite Torsion Lattice Compact Statement
-- statement:
--   Definitions and structural lemmas for Finite Torsion Lattice Compact Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteTorsionLatticeCompactStatement.lean

import Mathlib
import Definitions.hex_45.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTorsionLatticeCompact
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


