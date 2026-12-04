-- Prove2me | Definitions.hex_c6.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimStableSubspace
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDimStableSubspace
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T17:53:53.832606+00:00
-- url     : https://prove2.me/theorems/c62b43a8-2c02-5fd2-b55c-f03b26acea72
-- title:
--   Finite Dim Stable Subspace
-- statement:
--   Definitions and structural lemmas for Finite Dim Stable Subspace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDimStableSubspace.lean

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_92.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CenterCommutesLieAction
import Definitions.hex_fe.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SkewHermitianLiePreservesStableStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL
namespace GlobalTheory.CompanionTheory.IrredMod
end GlobalTheory.CompanionTheory.IrredMod


