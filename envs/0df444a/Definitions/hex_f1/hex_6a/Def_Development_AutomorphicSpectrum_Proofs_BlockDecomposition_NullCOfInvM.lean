-- Prove2me | Definitions.hex_f1.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NullCOfInvM
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NullCOfInvM
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:26:08.614215+00:00
-- url     : https://prove2.me/theorems/f16aa74f-42b4-54bc-b06e-74b3f81b9952
-- title:
--   Null COf Inv M
-- statement:
--   Definitions and structural lemmas for Null COf Inv M, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NullCOfInvM.lean

import Mathlib
import Definitions.hex_16.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace GlobalTheory.CompanionTheory.RswCell.NullCompl
open PositivityTheory.Rg.Rsw.Cell
variable {G : Type} [Group G]
variable [TopologicalSpace G]
end GlobalTheory.CompanionTheory.RswCell.NullCompl


