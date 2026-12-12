-- Prove2me | Definitions.hex_1e.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NodeFunctionLeviDecomposition
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NodeFunctionLeviDecomposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:43:56.174209+00:00
-- url     : https://prove2.me/theorems/1e495759-dcc4-5905-9e81-accd55ee4353
-- title:
--   Node Function Levi Decomposition
-- statement:
--   Definitions and structural lemmas for Node Function Levi Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NodeFunctionLeviDecomposition.lean

import Mathlib
import Definitions.hex_7b.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviFactorOfUnipotentDecompStatement
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
noncomputable section
namespace GlobalTheory.CompanionTheory.LimV.NodeApply
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
end GlobalTheory.CompanionTheory.LimV.NodeApply
end


