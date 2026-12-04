-- Prove2me | Definitions.hex_7c.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffAdjugateEntry
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContDiffAdjugateEntry
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T16:25:14.463663+00:00
-- url     : https://prove2.me/theorems/7cda2894-670b-5b36-a7da-da226bb6de6d
-- title:
--   Cont Diff Adjugate Entry
-- statement:
--   Definitions and structural lemmas for Cont Diff Adjugate Entry, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContDiffAdjugateEntry.lean

import Mathlib
import Definitions.hex_1b.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LdpContDiffOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep GlobalTheory.CompanionTheory.WaveCp.Rep.Mol
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.HfSmooth
end GlobalTheory.CompanionTheory.WaveCp.Rep.Mol.HfSmooth


