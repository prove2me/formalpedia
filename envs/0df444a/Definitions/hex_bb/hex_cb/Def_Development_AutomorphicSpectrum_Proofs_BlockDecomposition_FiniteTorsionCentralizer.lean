-- Prove2me | Definitions.hex_bb.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTorsionCentralizer
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTorsionCentralizer
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T18:28:42.012504+00:00
-- url     : https://prove2.me/theorems/bbcbe371-25ef-54fd-bdb2-3db0bf6ce6ff
-- title:
--   Finite Torsion Centralizer
-- statement:
--   Definitions and structural lemmas for Finite Torsion Centralizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteTorsionCentralizer.lean

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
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
namespace GlobalTheory.CompanionTheory.TorCent
end GlobalTheory.CompanionTheory.TorCent


