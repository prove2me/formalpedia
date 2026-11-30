-- Prove2me | Definitions.hex_45.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSqLeDominantRearrangement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSqLeDominantRearrangement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:48:34.230854+00:00
-- url     : https://prove2.me/theorems/45400df2-5898-5896-a619-02ebed017bac
-- title:
--   Norm Sq Le Dominant Rearrangement
-- statement:
--   Definitions and structural lemmas for Norm Sq Le Dominant Rearrangement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormSqLeDominantRearrangement.lean

import Mathlib
import Definitions.hex_ef.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_DiracOfDiracZeroModule
import Definitions.hex_0a.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVector
import Definitions.hex_80.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiracKHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
namespace GlobalTheory.CompanionTheory.DiracKType0
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.InjHw GlobalTheory.CompanionTheory.DiracK
variable {n : ℕ}
end GlobalTheory.CompanionTheory.DiracKType0


