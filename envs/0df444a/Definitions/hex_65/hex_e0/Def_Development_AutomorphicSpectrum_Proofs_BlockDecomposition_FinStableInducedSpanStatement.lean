-- Prove2me | Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStableInducedSpanStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStableInducedSpanStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T16:57:09.788521+00:00
-- url     : https://prove2.me/theorems/65e0f447-65f9-5af5-8970-53c8b7b90eb7
-- title:
--   Fin Stable Induced Span Statement
-- statement:
--   Definitions and structural lemmas for Fin Stable Induced Span Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinStableInducedSpanStatement.lean

import Mathlib
import Definitions.hex_a0.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStableInducedSpan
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


