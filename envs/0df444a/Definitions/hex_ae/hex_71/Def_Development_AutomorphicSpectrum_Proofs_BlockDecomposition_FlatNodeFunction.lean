-- Prove2me | Definitions.hex_ae.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatNodeFunction
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatNodeFunction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:17:36.456657+00:00
-- url     : https://prove2.me/theorems/ae71ef6e-aebe-56d1-8d14-c6fde5ca8aa4
-- title:
--   Flat Node Function
-- statement:
--   Definitions and structural lemmas for Flat Node Function, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlatNodeFunction.lean

import Mathlib
import Definitions.hex_b4.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NodeFunctionLeviDecompositionStatement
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
namespace GlobalTheory.CompanionTheory.LimV.NodeFlat
end GlobalTheory.CompanionTheory.LimV.NodeFlat


