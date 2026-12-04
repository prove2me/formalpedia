-- Prove2me | Definitions.hex_74.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteMassProductFormula
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteMassProductFormula
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T18:31:24.693587+00:00
-- url     : https://prove2.me/theorems/7450678d-053d-5f2e-bb32-fd1d7d9d16e6
-- title:
--   Finite Mass Product Formula
-- statement:
--   Definitions and structural lemmas for Finite Mass Product Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteMassProductFormula.lean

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
noncomputable section
open GlobalTheory.BCT
namespace GlobalTheory.CompanionTheory.MassProd
section Cards
variable {A B C : Type} [Group A] [Group B] [Group C]
end Cards
section Top
variable {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G'] [TopologicalSpace G']
  [IsTopologicalGroup G']
end Top
end GlobalTheory.CompanionTheory.MassProd
end


