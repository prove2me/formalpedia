-- Prove2me | Definitions.hex_70.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalConditionsOfEquiv
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalConditionsOfEquiv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:39:03.954693+00:00
-- url     : https://prove2.me/theorems/70549760-3206-561b-9bbd-c084b828b0fe
-- title:
--   Local Conditions Of Equiv
-- statement:
--   Definitions and structural lemmas for Local Conditions Of Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalConditionsOfEquiv.lean

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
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
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin GlobalTheory.CompanionTheory.LocalHypotheses
open scoped Classical
noncomputable section
namespace GlobalTheory.CompanionTheory.TransportLoc
variable {G G' : Type} [Group G] [Group G']
variable [TopologicalSpace G] [TopologicalSpace G']
end GlobalTheory.CompanionTheory.TransportLoc
end


