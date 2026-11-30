-- Prove2me | Definitions.hex_17.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetVectorLiftDominant
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetVectorLiftDominant
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T05:55:40.355184+00:00
-- url     : https://prove2.me/theorems/17977eea-b5a1-511f-aded-0af9e825d29e
-- title:
--   Jacquet Vector Lift Dominant
-- statement:
--   Definitions and structural lemmas for Jacquet Vector Lift Dominant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetVectorLiftDominant.lean

import Mathlib
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_fc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFixedVectorProjectionStatement
import Definitions.hex_9c.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupFiniteCosetRepsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep PositivityTheory.SphericalProduct
namespace GlobalTheory.CompanionTheory.CassPush
section SlopeTestRemainingChoices
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
end SlopeTestRemainingChoices
section Avg
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type} [AddCommGroup V] [Module ℂ V]
end Avg
section Dom
variable {G : Type} [Group G] [TopologicalSpace G]
end Dom
end GlobalTheory.CompanionTheory.CassPush


