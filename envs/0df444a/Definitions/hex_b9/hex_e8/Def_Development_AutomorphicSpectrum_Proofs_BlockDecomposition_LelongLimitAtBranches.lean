-- Prove2me | Definitions.hex_b9.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LelongLimitAtBranches
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LelongLimitAtBranches
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T01:21:15.335174+00:00
-- url     : https://prove2.me/theorems/b9e84492-6de1-56d3-8efa-5038a5634160
-- title:
--   Lelong Limit At Branches
-- statement:
--   Definitions and structural lemmas for Lelong Limit At Branches, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LelongLimitAtBranches.lean

import Mathlib
import Definitions.hex_1c.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BranchProperAtPointHolds
import Definitions.hex_2b.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BranchIntDecompose
import Definitions.hex_1d.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SliceBranchInt
import Definitions.hex_67.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLelongLimitAtBranches
import Definitions.hex_fa.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PLelongLimitAtBranches
import Definitions.hex_5b.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPolydiscLelongLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.Ar.Lelong
open GroundTheory.Heights₂.Heights
end GlobalTheory.CompanionTheory.Ar.Lelong


