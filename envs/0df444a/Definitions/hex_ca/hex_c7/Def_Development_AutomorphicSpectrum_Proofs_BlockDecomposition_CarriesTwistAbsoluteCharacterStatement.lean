-- Prove2me | Definitions.hex_ca.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesTwistAbsoluteCharacterStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesTwistAbsoluteCharacterStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T16:57:30.837947+00:00
-- url     : https://prove2.me/theorems/cac780f3-c6b0-52d7-b958-d670f1bd6324
-- title:
--   Carries Twist Absolute Character Statement
-- statement:
--   Definitions and structural lemmas for Carries Twist Absolute Character Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CarriesTwistAbsoluteCharacterStatement.lean

import Mathlib
import Definitions.hex_2b.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesTwistAbsoluteCharacter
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


